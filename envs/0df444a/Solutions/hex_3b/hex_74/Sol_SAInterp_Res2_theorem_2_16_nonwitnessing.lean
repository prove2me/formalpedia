-- Prove2me | solution 1 for SAInterp.Res2.theorem_2_16_nonwitnessing
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:54:39.869629+00:00
-- url     : https://prove2.me/submissions/4a7fc41f-b7b7-48ec-a58a-31ee0983266f

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
import Definitions.hex_a9.hex_3c.Def_SAInterp_Res2_SherAdams
import Definitions.hex_c3.hex_b4.Def_SAInterp_Res2_Indicator

namespace T216
open MultiplierAssoc206.Resolution SAInterp.Res2 MvPolynomial
open Classical

variable {α : Type}

/-- the variable of a literal -/
def var (l : Literal α) : α ⊕ α := if l.2 then Sum.inl l.1 else Sum.inr l.1

/-- the literal of a variable -/
def lit (v : α ⊕ α) : Literal α := Sum.elim (fun i => (i, true)) (fun i => (i, false)) v

theorem var_lit (v : α ⊕ α) : var (lit v) = v := by
  cases v <;> simp [var, lit]

theorem lit_var (l : Literal α) : lit (var l) = l := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [var, lit]

theorem var_inj : Function.Injective (var : Literal α → α ⊕ α) :=
  Function.LeftInverse.injective lit_var

theorem lit_inj : Function.Injective (lit : α ⊕ α → Literal α) :=
  Function.LeftInverse.injective var_lit

theorem litPoly_eq (l : Literal α) : litPoly l = X (var l) := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [litPoly, var, xv, xbar]

/-- exponent vector of a conjunction -/
noncomputable def ex (C : Conjunction α) : α ⊕ α →₀ ℕ := ∑ l ∈ C, Finsupp.single (var l) 1

theorem conjPoly_eq (C : Conjunction α) : conjPoly C = monomial (ex C) 1 := by
  unfold conjPoly ex
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, litPoly_eq, X, monomial_mul, one_mul]

theorem ex_ge (C : Conjunction α) (l : Literal α) (hl : l ∈ C) : 1 ≤ ex C (var l) := by
  unfold ex
  rw [Finsupp.finset_sum_apply]
  have : (Finsupp.single (var l) 1 : α ⊕ α →₀ ℕ) (var l) ≤
      ∑ i ∈ C, (Finsupp.single (var i) 1 : α ⊕ α →₀ ℕ) (var l) :=
    Finset.single_le_sum (f := fun i => (Finsupp.single (var i) 1 : α ⊕ α →₀ ℕ) (var l))
      (fun _ _ => Nat.zero_le _) hl
  simpa using this


theorem ex_pos_iff (C : Conjunction α) (v : α ⊕ α) : 0 < ex C v ↔ lit v ∈ C := by
  constructor
  · intro h
    by_contra hn
    have : ex C v = 0 := by
      unfold ex
      rw [Finsupp.finset_sum_apply]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finsupp.single_apply, if_neg]
      intro hv
      exact hn (by rw [← hv, lit_var]; exact hl)
    omega
  · intro h
    have := ex_ge C (lit v) h
    rw [var_lit] at this
    exact this

section bool
variable {V : Type} [Fintype V] {size : V → ℕ}

theorem monoLits_ex (w : V → ℕ) (C : Conjunction (BoolVar w)) : monoLits w (ex C) = C := by
  ext ⟨b, t⟩
  unfold monoLits
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq, ex_pos_iff, lit, Sum.elim_inl, Sum.elim_inr]
  cases t <;> simp

/-- the indicator conjunction of a partial assignment -/
noncomputable def cOf (σ : PartialAssignment size) : IndConj size :=
  Finset.univ.filter fun x : Indicator size => σ x.1 = some x.2

theorem chi_eq (σ : PartialAssignment size) : chi σ = indConj (cOf σ) := by
  unfold chi indConj cOf
  congr 1
  rw [Finset.prod_filter, ← Finset.univ_sigma_univ, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases h : σ v with
  | none => simp [h]
  | some j =>
    simp only [h, Option.some.injEq]
    rw [Finset.prod_ite_eq Finset.univ j (fun i => (X ⟨v, i⟩ : IndPoly size))]
    simp

theorem testBit_inj (w a b : ℕ) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : ∀ k < w, a.testBit k = b.testBit k) : a = b := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < w
  · exact h k hk
  · have hp : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hp)]

end bool
end T216

open MultiplierAssoc206.Resolution SAInterp.Res2 T216 MvPolynomial in
theorem solution {V : Type} [Fintype V] (size w : V → ℕ)
    (hw : ∀ v, size v = 2 ^ w v) (d : ℕ) (D : IndAlg size → ℝ) (hD : IsIndicatorDesign d D)
    (F : MVCNF size) (hF : IsIndNonwitnessing F d D) :
    IsNonwitnessing (cnfBool w F) d (booleanization w D) := by
  classical
  intro Ci hCi C hW hcard
  obtain ⟨Cl, hCl, rfl⟩ := Finset.mem_image.1 hCi
  have hb : booleanization w D (conjPoly C) = boolizeMono w D (ex C) := by
    unfold booleanization
    rw [conjPoly_eq, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial,
      if_pos rfl, one_mul]
  rw [hb]
  unfold boolizeMono
  rw [monoLits_ex]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  obtain ⟨hdom, hsat⟩ := (Finset.mem_filter.1 hσ).2
  rw [chi_eq]
  refine hF Cl hCl (cOf σ) ?_ ?_
  · intro a ha ⟨x, hx, hne⟩
    apply hne
    -- the boolean assignment of `a`
    let b : BoolVar w → Bool := fun y => (a y.1).val.testBit y.2.val
    have hbC : ConjSat b C := by
      intro l hl
      obtain ⟨j, hj, hbit⟩ := hsat l hl
      have haj : a l.1.1 = j := ha ⟨l.1.1, j⟩ (by simp [cOf, hj])
      show (a l.1.1).val.testBit l.1.2.val = l.2
      rw [haj]; exact hbit
    have hns := hW b hbC
    have hbits : ∀ k : Fin (w x.1), (a x.1).val.testBit k.val = x.2.val.testBit k.val := by
      intro k
      by_contra hk
      apply hns
      refine ⟨negLit ((⟨x.1, k⟩ : BoolVar w), x.2.val.testBit k.val), ?_, ?_⟩
      · unfold clauseBool
        rw [Finset.mem_biUnion]
        refine ⟨x, hx, Finset.mem_image_of_mem _ ?_⟩
        unfold indBool
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      · show (a x.1).val.testBit k.val = !(x.2.val.testBit k.val)
        cases h1 : (a x.1).val.testBit k.val <;> cases h2 : x.2.val.testBit k.val <;>
          simp_all
    apply Fin.ext
    refine testBit_inj (w x.1) _ _ ?_ ?_ fun k hk => hbits ⟨k, hk⟩
    · exact lt_of_lt_of_eq (a x.1).isLt (hw x.1)
    · exact lt_of_lt_of_eq x.2.isLt (hw x.1)
  · refine le_trans ?_ hcard
    unfold bdeg
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := C) (f := fun l => l.1.1))
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    have hs : σ x.1 = some x.2 := (Finset.mem_filter.1 hx).2
    exact (hdom x.1).1 (by rw [hs]; rfl)
