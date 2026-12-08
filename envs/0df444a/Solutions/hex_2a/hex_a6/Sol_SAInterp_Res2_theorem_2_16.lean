-- Prove2me | solution 1 for SAInterp.Res2.theorem_2_16
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:04:12.980043+00:00
-- url     : https://prove2.me/submissions/4effb819-278f-4f39-8376-00eca4eb4d7f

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

section full
variable {V : Type} [Fintype V] {size : V → ℕ}

/-- the assignments summed by `boolizeMono` for the literal set `L` -/
noncomputable def Sf (w : V → ℕ) (L : Conjunction (BoolVar w)) : Finset (PartialAssignment size) :=
  (Finset.univ : Finset (PartialAssignment size)).filter (fun σ =>
      (∀ v, (σ v).isSome ↔ v ∈ L.image (fun l => l.1.1)) ∧ ∀ l ∈ L, PSatBit σ l)

noncomputable def Bs (w : V → ℕ) (D : IndAlg size → ℝ) (L : Conjunction (BoolVar w)) : ℝ :=
  ∑ σ ∈ Sf w L, D (chi σ)

theorem bm_eq (w : V → ℕ) (D : IndAlg size → ℝ) (m : BoolVar w ⊕ BoolVar w →₀ ℕ) :
    boolizeMono w D m = Bs w D (monoLits w m) := rfl

/-- the linear extension -/
noncomputable def Lin (w : V → ℕ) (D : IndAlg size → ℝ) : DualPoly (BoolVar w) →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials (BoolVar w ⊕ BoolVar w) ℝ).constr ℝ (fun m => boolizeMono w D m)

theorem Lin_mono (w : V → ℕ) (D : IndAlg size → ℝ) (m : BoolVar w ⊕ BoolVar w →₀ ℕ) :
    Lin w D (monomial m 1) = boolizeMono w D m := by
  unfold Lin
  have h : monomial m (1 : ℝ) = MvPolynomial.basisMonomials (BoolVar w ⊕ BoolVar w) ℝ m := by
    rw [MvPolynomial.coe_basisMonomials]
  rw [h, Module.Basis.constr_basis]

theorem bool_eq_Lin (w : V → ℕ) (D : IndAlg size → ℝ) (p : DualPoly (BoolVar w)) :
    booleanization w D p = Lin w D p := by
  unfold booleanization
  conv_rhs => rw [← support_sum_monomial_coeff p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : monomial m (coeff m p) = (coeff m p) • (monomial m (1 : ℝ)) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, Lin_mono, smul_eq_mul]

theorem monoLits_eq (w : V → ℕ) (m : BoolVar w ⊕ BoolVar w →₀ ℕ) :
    monoLits w m = m.support.image lit := by
  ext ⟨b, t⟩
  unfold monoLits
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq, Finsupp.mem_support_iff]
  constructor
  · rintro (⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
    · exact ⟨Sum.inl a, by omega, rfl⟩
    · exact ⟨Sum.inr a, by omega, rfl⟩
  · rintro ⟨v, hv, hl⟩
    rcases v with a | a
    · simp only [lit, Sum.elim_inl, Prod.mk.injEq] at hl
      exact Or.inl ⟨a, by omega, hl.1, hl.2⟩
    · simp only [lit, Sum.elim_inr, Prod.mk.injEq] at hl
      exact Or.inr ⟨a, by omega, hl.1, hl.2⟩

theorem monoLits_add_single (w : V → ℕ) (m : BoolVar w ⊕ BoolVar w →₀ ℕ)
    (v : BoolVar w ⊕ BoolVar w) (k : ℕ) (hk : 0 < k) :
    monoLits w (m + Finsupp.single v k) = insert (lit v) (monoLits w m) := by
  rw [monoLits_eq, monoLits_eq, ← Finset.image_insert]
  congr 1
  ext u
  simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
    Finset.mem_insert]
  by_cases h : v = u
  · subst h; simp; omega
  · simp [h, Ne.symm h]

end full

section split
variable {V : Type} [Fintype V] {size : V → ℕ}

/-- factor of `χ_σ` at the variable `u` -/
noncomputable def G (σ : PartialAssignment size) (u : V) : IndPoly size :=
  match σ u with
  | none => 1
  | some j => X ⟨u, j⟩

theorem chi_def (σ : PartialAssignment size) :
    chi σ = Ideal.Quotient.mk (indIdeal size) (∏ u, G σ u) := rfl

theorem G_update (σ : PartialAssignment size) (v : V) (y : Option (Fin (size v))) :
    (fun u => G (Function.update σ v y) u) =
      Function.update (fun u => G σ u) v (match y with
        | none => 1
        | some j => X ⟨v, j⟩) := by
  funext u
  by_cases h : u = v
  · subst h; simp [G]
  · simp [G, Function.update_of_ne h]

theorem sumX (v : V) :
    Ideal.Quotient.mk (indIdeal size) (∑ j : Fin (size v), (X ⟨v, j⟩ : IndPoly size)) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (indIdeal size)), eq_comm, Ideal.Quotient.eq]
  exact Ideal.subset_span (Or.inl (Or.inl ⟨v, rfl⟩))

theorem chi_update (σ : PartialAssignment size) (v : V) (y : Option (Fin (size v))) :
    chi (Function.update σ v y) = Ideal.Quotient.mk (indIdeal size)
      ((match y with
        | none => (1 : IndPoly size)
        | some j => X ⟨v, j⟩) * ∏ u ∈ Finset.univ \ {v}, G σ u) := by
  rw [chi_def, G_update, Finset.prod_update_of_mem (Finset.mem_univ v)]

theorem chi_split (σ : PartialAssignment size) (v : V) (hv : σ v = none) :
    chi σ = ∑ j : Fin (size v), chi (Function.update σ v (some j)) := by
  have h0 : σ = Function.update σ v none := by rw [← hv, Function.update_eq_self]
  conv_lhs => rw [h0]
  rw [chi_update]
  simp only [chi_update]
  rw [← map_sum, ← Finset.sum_mul, map_mul, map_mul, sumX, map_one]

theorem Dind_zero {d : ℕ} {D : IndAlg size → ℝ} (hD : IsIndicatorDesign d D) : D 0 = 0 := by
  have := hD.linearity 0 0 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
  simpa using this

theorem Dind_sum {d : ℕ} {D : IndAlg size → ℝ} (hD : IsIndicatorDesign d D) {ι : Type}
    (s : Finset ι) (f : ι → IndAlg size) (h : ∀ i ∈ s, f i ∈ indAlgLE size d) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Dind_zero hD
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hD.linearity 1 1 (f a) (∑ i ∈ s, f i) (h a (Finset.mem_insert_self a s))
      (Submodule.sum_mem _ fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [one_smul, one_mul] at h1
    rw [h1, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem card_update (σ : PartialAssignment size) (v : V) (y : Option (Fin (size v))) :
    PartialAssignment.card (Function.update σ v y) ≤ σ.card + 1 := by
  unfold PartialAssignment.card
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le v _)
  intro u hu
  rw [Finset.mem_filter] at hu
  rw [Finset.mem_insert, Finset.mem_filter]
  by_cases h : u = v
  · exact Or.inl h
  · rw [Function.update_of_ne h] at hu
    exact Or.inr hu

variable (w : V → ℕ)

noncomputable def Iv (L : Conjunction (BoolVar w)) : Finset V := L.image (fun l => l.1.1)

noncomputable def U (L : Conjunction (BoolVar w)) (v : V) : Finset (PartialAssignment size) :=
  (Finset.univ : Finset (PartialAssignment size)).filter (fun σ =>
      (∀ u, (σ u).isSome ↔ u ∈ insert v (Iv w L)) ∧ ∀ l ∈ L, PSatBit σ l)

theorem Sf_insert (L : Conjunction (BoolVar w)) (b : BoolVar w) (t : Bool) :
    (Sf w (insert (b, t) L) : Finset (PartialAssignment size)) =
      (U w L b.1).filter (fun σ => PSatBit σ (b, t)) := by
  ext σ
  simp only [Sf, U, Iv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_insert,
    Finset.forall_mem_insert]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h3⟩, h2⟩
  · rintro ⟨h, h2⟩
    obtain ⟨h1, h3⟩ := (Finset.mem_filter.1 h).2
    exact ⟨h1, h2, h3⟩

theorem split_U (D : IndAlg size → ℝ) (L : Conjunction (BoolVar w)) (b : BoolVar w) :
    Bs w D (insert (b, true) L) + Bs w D (insert (b, false) L) =
      ∑ σ ∈ (U w L b.1 : Finset (PartialAssignment size)), D (chi σ) := by
  unfold Bs
  rw [Sf_insert, Sf_insert]
  have hf : (U w L b.1 : Finset (PartialAssignment size)).filter (fun σ => PSatBit σ (b, false)) =
      (U w L b.1).filter (fun σ => ¬ PSatBit σ (b, true)) := by
    refine Finset.filter_congr fun σ hσ => ?_
    have hdom := ((Finset.mem_filter.1 hσ).2.1 b.1).2 (Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hdom
    unfold PSatBit
    simp only [hj, Option.some.injEq, exists_eq_left']
    cases j.val.testBit b.2.val <;> simp
  rw [hf, Finset.sum_filter_add_sum_filter_not]

theorem U_mem (L : Conjunction (BoolVar w)) (v : V) (hv : v ∈ Iv w L) :
    (U w L v : Finset (PartialAssignment size)) = Sf w L := by
  unfold U Sf
  rw [Finset.insert_eq_of_mem hv]
  rfl

theorem none_of_Sf (L : Conjunction (BoolVar w)) (v : V) (hv : v ∉ Iv w L)
    (σ : PartialAssignment size) (hσ : σ ∈ Sf w L) : σ v = none := by
  have h := ((Finset.mem_filter.1 hσ).2.1 v)
  cases hs : σ v with
  | none => rfl
  | some j => exact absurd (h.1 (by rw [hs]; rfl)) hv

theorem psat_update (σ : PartialAssignment size) (v : V) (y : Option (Fin (size v)))
    (l : Literal (BoolVar w)) (hl : l.1.1 ≠ v) :
    PSatBit (Function.update σ v y) l ↔ PSatBit σ l := by
  unfold PSatBit
  rw [Function.update_of_ne hl]

theorem U_not_mem (L : Conjunction (BoolVar w)) (v : V) (hv : v ∉ Iv w L)
    (f : PartialAssignment size → ℝ) :
    ∑ σ ∈ (U w L v : Finset (PartialAssignment size)), f σ =
      ∑ σ ∈ Sf w L, ∑ j : Fin (size v), f (Function.update σ v (some j)) := by
  have hLv : ∀ l ∈ L, l.1.1 ≠ v := fun l hl h => hv (h ▸ Finset.mem_image_of_mem _ hl)
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Function.update p.1 v (some p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have hσ := (Finset.mem_product.1 hp).1
    obtain ⟨hdom, hsat⟩ := (Finset.mem_filter.1 hσ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u => ?_, fun l hl => ?_⟩
    · by_cases h : u = v
      · subst h; simp
      · rw [Function.update_of_ne h, hdom u, Finset.mem_insert]
        exact ⟨Or.inr, fun h' => h'.resolve_left h⟩
    · exact (psat_update w _ v _ l (hLv l hl)).2 (hsat l hl)
  · intro p hp q hq heq
    have h1 := none_of_Sf w L v hv p.1 (Finset.mem_product.1 hp).1
    have h2 := none_of_Sf w L v hv q.1 (Finset.mem_product.1 hq).1
    have hv' := congrFun heq v
    simp only [Function.update_self, Option.some.injEq] at hv'
    refine Prod.ext (funext fun u => ?_) hv'
    by_cases h : u = v
    · subst h; rw [h1, h2]
    · have := congrFun heq u
      simpa [Function.update_of_ne h] using this
  · intro σ' hσ'
    obtain ⟨hdom, hsat⟩ := (Finset.mem_filter.1 hσ').2
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((hdom v).2 (Finset.mem_insert_self _ _))
    refine ⟨(Function.update σ' v none, j), ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u => ?_,
        fun l hl => ?_⟩, Finset.mem_univ _⟩
      · by_cases h : u = v
        · subst h; simp [Iv] at hv ⊢; exact hv
        · show (Function.update σ' v none u).isSome = true ↔ u ∈ Iv w L
          rw [Function.update_of_ne h, hdom u, Finset.mem_insert]
          exact ⟨fun h' => h'.resolve_left h, Or.inr⟩
      · exact (psat_update w _ v _ l (hLv l hl)).2 (hsat l hl)
    · simp only [Function.update_idem]
      rw [← hj, Function.update_eq_self]
  · intro p hp
    rfl

theorem card_Sf (L : Conjunction (BoolVar w)) (σ : PartialAssignment size) (hσ : σ ∈ Sf w L) :
    σ.card = (Iv w L).card := by
  unfold PartialAssignment.card
  congr 1
  ext u
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact (Finset.mem_filter.1 hσ).2.1 u

theorem split {d : ℕ} {D : IndAlg size → ℝ} (hD : IsIndicatorDesign d D)
    (L : Conjunction (BoolVar w)) (b : BoolVar w) (hcard : (Iv w L).card + 1 ≤ d) :
    Bs w D L = Bs w D (insert (b, true) L) + Bs w D (insert (b, false) L) := by
  rw [split_U]
  by_cases hv : b.1 ∈ Iv w L
  · rw [U_mem w L b.1 hv]; rfl
  · rw [U_not_mem w L b.1 hv]
    unfold Bs
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [chi_split σ b.1 (none_of_Sf w L b.1 hv σ hσ)]
    refine Dind_sum hD _ _ fun j _ => Submodule.subset_span ⟨_, ?_, rfl⟩
    have := card_update σ b.1 (some j)
    rw [card_Sf w L σ hσ] at this
    omega

end split

section final
variable {V : Type} [Fintype V] {size : V → ℕ} (w : V → ℕ)

theorem Sf_empty :
    (Sf w (∅ : Conjunction (BoolVar w)) : Finset (PartialAssignment size)) = {fun _ => none} := by
  ext σ
  rw [Finset.mem_singleton]
  unfold Sf
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h, -⟩
    funext v
    cases hs : σ v with
    | none => rfl
    | some j =>
      have := (h v).1 (by rw [hs]; rfl)
      simp at this
  · rintro rfl
    exact ⟨Finset.mem_univ _, fun v => by simp, fun l hl => absurd hl (Finset.notMem_empty l)⟩

theorem chi_none : chi (fun _ => none : PartialAssignment size) = 1 := by
  rw [chi_def]
  simp [G]

theorem Lin_bool (D : IndAlg size → ℝ) (p : DualPoly (BoolVar w)) (j : BoolVar w) :
    Lin w D (p * (xv j ^ 2 - xv j)) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    have hX : (X (Sum.inl j) : DualPoly (BoolVar w)) =
        monomial (Finsupp.single (Sum.inl j) 1) 1 := rfl
    have h1 : monomial m a * (xv j ^ 2 - xv j) =
        a • (monomial (m + Finsupp.single (Sum.inl j) 2) (1 : ℝ)) -
          a • monomial (m + Finsupp.single (Sum.inl j) 1) (1 : ℝ) := by
      unfold xv
      rw [mul_sub, X_pow_eq_monomial, hX, monomial_mul, monomial_mul, smul_monomial,
        smul_monomial]
      simp
    rw [h1, map_sub, map_smul, map_smul, Lin_mono, Lin_mono, bm_eq, bm_eq,
      monoLits_add_single w m _ 2 (by norm_num), monoLits_add_single w m _ 1 (by norm_num),
      sub_self]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

theorem Lin_comp {d : ℕ} {D : IndAlg size → ℝ} (hD : IsIndicatorDesign d D)
    (m : BoolVar w ⊕ BoolVar w →₀ ℕ) (a : ℝ) (j : BoolVar w)
    (hm : (m.sum fun _ e => e) + 1 ≤ d) :
    Lin w D (monomial m a * (1 - xv j - xbar j)) = 0 := by
  have hX : ∀ v : BoolVar w ⊕ BoolVar w, (X v : DualPoly (BoolVar w)) =
      monomial (Finsupp.single v 1) 1 := fun _ => rfl
  have h1 : monomial m a * (1 - xv j - xbar j) =
      a • (monomial m (1 : ℝ)) - a • (monomial (m + Finsupp.single (Sum.inl j) 1) (1 : ℝ)) -
        a • monomial (m + Finsupp.single (Sum.inr j) 1) (1 : ℝ) := by
    unfold xv xbar
    rw [mul_sub, mul_sub, mul_one, hX, hX, monomial_mul, monomial_mul, smul_monomial,
      smul_monomial, smul_monomial]
    simp
  have hcard : (Iv w (monoLits w m)).card + 1 ≤ d := by
    have h2 : (Iv w (monoLits w m)).card ≤ (monoLits w m).card := Finset.card_image_le
    have h3 : (monoLits w m).card ≤ m.support.card := by
      rw [monoLits_eq]; exact Finset.card_image_le
    have h4 : m.support.card ≤ m.sum fun _ e => e := by
      unfold Finsupp.sum
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
    omega
  have hs := split w hD (monoLits w m) j hcard
  have e1 : lit (Sum.inl j : BoolVar w ⊕ BoolVar w) = (j, true) := rfl
  have e2 : lit (Sum.inr j : BoolVar w ⊕ BoolVar w) = (j, false) := rfl
  rw [h1, map_sub, map_sub, map_smul, map_smul, map_smul, Lin_mono, Lin_mono, Lin_mono, bm_eq,
    bm_eq, bm_eq, monoLits_add_single w m _ 1 (by norm_num),
    monoLits_add_single w m _ 1 (by norm_num), e1, e2, hs]
  simp only [smul_eq_mul]
  ring

theorem design {d : ℕ} {D : IndAlg size → ℝ} (hD : IsIndicatorDesign d D) :
    IsDesign d (booleanization w D) := by
  have hB : booleanization w D = ⇑(Lin w D) := funext (bool_eq_Lin w D)
  rw [hB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (1 : DualPoly (BoolVar w)) = monomial 0 1 := rfl
    rw [h1, Lin_mono, bm_eq]
    have : monoLits w (0 : BoolVar w ⊕ BoolVar w →₀ ℕ) = ∅ := by rw [monoLits_eq]; simp
    rw [this]
    unfold Bs
    rw [Sf_empty, Finset.sum_singleton, chi_none]
    exact hD.normalization
  · intro a b p q _ _
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
  · intro p j _
    exact Lin_bool w D p j
  · intro p j hp
    have : p * (1 - xv j - xbar j) =
        ∑ m ∈ p.support, monomial m (coeff m p) * (1 - xv j - xbar j) := by
      rw [← Finset.sum_mul, support_sum_monomial_coeff]
    rw [this, map_sum]
    refine Finset.sum_eq_zero fun m hm => Lin_comp w hD m _ j ?_
    have := le_totalDegree hm
    omega

theorem Iv_conj (C : IndConj size) (v : V) :
    v ∈ (conjBool w C).image (fun l => l.1.1) ↔
      (∃ i : Fin (size v), (⟨v, i⟩ : Indicator size) ∈ C) ∧ 0 < w v := by
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.1 hl
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
    exact ⟨⟨x.2, hx⟩, k.pos⟩
  · rintro ⟨⟨i, hi⟩, h0⟩
    exact Finset.mem_image.2 ⟨((⟨v, ⟨0, h0⟩⟩ : BoolVar w), i.val.testBit 0),
      Finset.mem_biUnion.2 ⟨⟨v, i⟩, hi, Finset.mem_image.2 ⟨⟨0, h0⟩, Finset.mem_univ _, rfl⟩⟩, rfl⟩

theorem Sf_val (hw : ∀ v, size v = 2 ^ w v) (C : IndConj size) (σ : PartialAssignment size)
    (hσ : σ ∈ Sf w (conjBool w C)) (v : V) (i : Fin (size v))
    (hi : (⟨v, i⟩ : Indicator size) ∈ C) (h0 : 0 < w v) : σ v = some i := by
  have hsat := (Finset.mem_filter.1 hσ).2.2
  have hl : ∀ k : Fin (w v), ((⟨v, k⟩ : BoolVar w), i.val.testBit k.val) ∈ conjBool w C :=
    fun k => Finset.mem_biUnion.2 ⟨⟨v, i⟩, hi, Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := hsat _ (hl ⟨0, h0⟩)
  have hj : σ v = some j := hj
  rw [hj]
  congr 1
  refine Fin.ext (testBit_inj (w v) j i (lt_of_lt_of_eq j.isLt (hw v))
    (lt_of_lt_of_eq i.isLt (hw v)) fun k hk => ?_)
  obtain ⟨j', hj', hb⟩ := hsat _ (hl ⟨k, hk⟩)
  have hj' : σ v = some j' := hj'
  obtain rfl := Option.some.inj (hj.symm.trans hj')
  exact hb

/-- the canonical assignment of a consistent indicator conjunction -/
noncomputable def s0 (C : IndConj size) : PartialAssignment size := fun v =>
  if h : (∃ j : Fin (size v), (⟨v, j⟩ : Indicator size) ∈ C) ∧ 0 < w v then some h.1.choose
  else none

def Cons (C : IndConj size) : Prop :=
  ∀ v (i k : Fin (size v)), (⟨v, i⟩ : Indicator size) ∈ C → (⟨v, k⟩ : Indicator size) ∈ C → i = k

theorem s0_some (C : IndConj size) (hc : Cons C) (v : V) (i : Fin (size v))
    (hi : (⟨v, i⟩ : Indicator size) ∈ C) (h0 : 0 < w v) : s0 w C v = some i := by
  have h : (∃ j : Fin (size v), (⟨v, j⟩ : Indicator size) ∈ C) ∧ 0 < w v := ⟨⟨i, hi⟩, h0⟩
  unfold s0
  rw [dif_pos h]
  congr 1
  exact hc v _ _ h.1.choose_spec hi

theorem s0_none (C : IndConj size) (v : V)
    (h : ¬ ((∃ j : Fin (size v), (⟨v, j⟩ : Indicator size) ∈ C) ∧ 0 < w v)) :
    s0 w C v = none := by
  unfold s0
  rw [dif_neg h]

theorem s0_isSome (C : IndConj size) (v : V) :
    (s0 w C v).isSome ↔ (∃ j : Fin (size v), (⟨v, j⟩ : Indicator size) ∈ C) ∧ 0 < w v := by
  by_cases h : (∃ j : Fin (size v), (⟨v, j⟩ : Indicator size) ∈ C) ∧ 0 < w v
  · unfold s0
    rw [dif_pos h]
    simp [h]
  · rw [s0_none w C v h]
    simp [h]

theorem X_one (hw : ∀ v, size v = 2 ^ w v) (x : Indicator size) (h0 : w x.1 = 0) :
    Ideal.Quotient.mk (indIdeal size) (X x) = 1 := by
  have hs : size x.1 = 1 := by rw [hw, h0, pow_zero]
  have h := sumX (size := size) x.1
  rw [Finset.sum_eq_single x.2
    (fun j _ hj => absurd (Fin.ext (by have := j.isLt; have := x.2.isLt; omega)) hj)
    (fun h => absurd (Finset.mem_univ _) h)] at h
  exact h

theorem indConj_s0 (hw : ∀ v, size v = 2 ^ w v) (C : IndConj size) (hc : Cons C) :
    indConj C = indConj (cOf (s0 w C)) := by
  have hf : C.filter (fun x => 0 < w x.1) = cOf (s0 w C) := by
    ext x
    simp only [cOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, h0⟩
      exact s0_some w C hc x.1 x.2 hx h0
    · intro h
      have h' : (s0 w C x.1).isSome := by rw [h]; rfl
      obtain ⟨⟨i, hi⟩, h0⟩ := (s0_isSome w C x.1).1 h'
      rw [s0_some w C hc x.1 i hi h0] at h
      have hx : (⟨x.1, x.2⟩ : Indicator size) ∈ C := by
        rw [← Option.some.inj h]; exact hi
      exact ⟨hx, h0⟩
  unfold indConj
  rw [← hf, map_prod, map_prod]
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) fun x hx hnx => X_one w hw x ?_
  by_contra h
  exact hnx (Finset.mem_filter.2 ⟨hx, by omega⟩)

theorem partB (hw : ∀ v, size v = 2 ^ w v) {d : ℕ} {D : IndAlg size → ℝ}
    (hD : IsIndicatorDesign d D) (C : IndConj size) :
    D (indConj C) = Bs w D (conjBool w C) := by
  by_cases hc : Cons C
  · have hmem : s0 w C ∈ Sf w (conjBool w C) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v => ?_, fun l hl => ?_⟩
      · rw [Iv_conj]; exact s0_isSome w C v
      · obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.1 hl
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
        unfold PSatBit
        exact ⟨x.2, s0_some w C hc x.1 x.2 hx k.pos, rfl⟩
    have huniq : ∀ σ ∈ (Sf w (conjBool w C) : Finset (PartialAssignment size)), σ = s0 w C := by
      intro σ hσ
      funext v
      by_cases h : (∃ j : Fin (size v), (⟨v, j⟩ : Indicator size) ∈ C) ∧ 0 < w v
      · obtain ⟨⟨i, hi⟩, h0⟩ := h
        rw [Sf_val w hw C σ hσ v i hi h0, s0_some w C hc v i hi h0]
      · rw [s0_none w C v h]
        have := (Finset.mem_filter.1 hσ).2.1 v
        rw [Iv_conj] at this
        cases hs : σ v with
        | none => rfl
        | some j => exact absurd (this.1 (by rw [hs]; rfl)) h
    have hS : (Sf w (conjBool w C) : Finset (PartialAssignment size)) = {s0 w C} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, huniq⟩
    unfold Bs
    rw [hS, Finset.sum_singleton, chi_eq, ← indConj_s0 w hw C hc]
  · unfold Cons at hc
    push_neg at hc
    obtain ⟨v, i, k, hi, hk, hik⟩ := hc
    have hne : (⟨v, k⟩ : Indicator size) ≠ ⟨v, i⟩ := fun h => hik (by simpa using h.symm)
    have hI : Ideal.Quotient.mk (indIdeal size) (X ⟨v, i⟩ * X ⟨v, k⟩ : IndPoly size) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr ⟨v, i, k, hik, rfl⟩))
    have hz : indConj C = 0 := by
      unfold indConj
      rw [← Finset.mul_prod_erase C _ hi,
        ← Finset.mul_prod_erase (C.erase ⟨v, i⟩) _ (Finset.mem_erase.2 ⟨hne, hk⟩), ← mul_assoc,
        map_mul, hI, zero_mul]
    rw [hz, Dind_zero hD]
    symm
    unfold Bs
    refine Finset.sum_eq_zero fun σ hσ => ?_
    exfalso
    have h0 : 0 < w v := by
      by_contra h
      have hw0 : w v = 0 := by omega
      have hs : size v = 1 := by rw [hw, hw0, pow_zero]
      exact hik (Fin.ext (by have := i.isLt; have := k.isLt; omega))
    have h1 := Sf_val w hw C σ hσ v i hi h0
    have h2 := Sf_val w hw C σ hσ v k hk h0
    rw [h1] at h2
    exact hik (Option.some.inj h2)

theorem bdeg_cOf (σ : PartialAssignment size) : bdeg (cOf σ) ≤ σ.card := by
  unfold bdeg PartialAssignment.card
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
  have := (Finset.mem_filter.1 hx).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [this]; rfl⟩

theorem bool_conj (D : IndAlg size → ℝ) (K : Conjunction (BoolVar w)) :
    booleanization w D (conjPoly K) = Bs w D K := by
  rw [bool_eq_Lin, conjPoly_eq, Lin_mono, bm_eq, monoLits_ex]

end final
end T216

open MultiplierAssoc206.Resolution SAInterp.Res2 MvPolynomial in
open Classical in
theorem solution {V : Type} [Fintype V] (size w : V → ℕ) (hw : ∀ v, size v = 2 ^ w v)
    (d : ℕ) (D : IndAlg size → ℝ) (hD : IsIndicatorDesign d D) :
    IsDesign d (booleanization w D) ∧
    (∀ C : IndConj size, bdeg C ≤ d →
      D (indConj C) = booleanization w D (conjPoly (conjBool w C))) ∧
    (IsIndPseudoexpectation d D → IsPseudoexpectation d (booleanization w D)) := by
  refine ⟨T216.design w hD, fun C _ => ?_, fun hP => ⟨T216.design w hD, fun K hK => ?_⟩⟩
  · rw [T216.bool_conj]; exact T216.partB w hw hD C
  · rw [T216.bool_conj]
    unfold T216.Bs
    refine Finset.sum_nonneg fun σ hσ => ?_
    rw [T216.chi_eq]
    refine hP.2 _ (le_trans (T216.bdeg_cOf σ) ?_)
    rw [T216.card_Sf w K σ hσ]
    exact le_trans Finset.card_image_le hK
