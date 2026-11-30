-- Prove2me | solution 1 for SATotalCoeffLB.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:42:59.505442+00:00
-- url     : https://prove2.me/submissions/b1c3175f-ad6e-4798-aabb-23423e5bbeaf

import Mathlib
import Definitions.hex_78.hex_d3.Def_SATotalCoeffLB_monoXY
import Definitions.hex_9c.hex_d0.Def_SATotalCoeffLB_phaseExp
import Definitions.hex_e4.hex_c7.Def_SATotalCoeffLB_qrank
import Definitions.hex_b7.hex_a2.Def_SATotalCoeffLB_formOf
import Definitions.hex_74.hex_e8.Def_SATotalCoeffLB_signProd
import Definitions.hex_35.hex_7d.Def_SATotalCoeffLB_Ae
import Theorems.hex_19.hex_d0.Thm_SATotalCoeffLB_lemma_18

open Matrix

namespace SATotalCoeffLB
namespace ForkA17

noncomputable def sgn (a : ZMod 2) : ℝ := (-1 : ℝ) ^ a.val

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  simp only [sgn, ZMod.val_add]
  rw [← neg_one_pow_eq_pow_mod_two, pow_add]

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rw [← sgn_add, CharTwo.add_self_eq_zero, sgn_zero]

lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  fin_cases a <;> simp [sgn]

lemma sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

lemma zmod2_eq_one_of_ne {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

lemma charSum {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, sgn (∑ i, c i * x i) =
      if c = 0 then (2 : ℝ) ^ (Fintype.card ι) else 0 := by
  split_ifs with hc
  · subst hc
    simp [sgn_zero, ZMod.card]
  · obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    have hj1 : c j = 1 := zmod2_eq_one_of_ne hj
    set F : (ι → ZMod 2) → ℝ := fun x => sgn (∑ i, c i * x i) with hF
    set v : ι → ZMod 2 := Pi.single j (1 : ZMod 2) with hv
    set S := ∑ x : ι → ZMod 2, F x with hS
    have h1 : S = ∑ x : ι → ZMod 2, F (x + v) :=
      (Equiv.sum_comp (Equiv.addRight v) F).symm
    have h2 : ∀ x : ι → ZMod 2, F (x + v) = - F x := by
      intro x
      simp only [hF]
      have : ∑ i, c i * ((x + v) i) = ∑ i, c i * x i + 1 := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp [hv, hj1]
        · intro b _ hb; simp [hv, hb]
        · simp
      rw [this, sgn_add, sgn_one]; ring
    have h3 : S = -S := by
      calc S = ∑ x : ι → ZMod 2, F (x + v) := h1
        _ = -S := by simp only [h2, Finset.sum_neg_distrib, hS]
    linarith

variable {n : ℕ}

/-! ### Monomials as characters -/

lemma zcases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma z01 : (0 : ZMod 2) ≠ 1 := by decide

lemma z11 : (1 : ZMod 2) + 1 = 0 := by decide

lemma ite_var (a : ZMod 2) (y : ZMod 2) :
    (if a = 1 then sgn y else 1) = sgn (a * y) := by
  rcases zcases a with rfl | rfl
  · rw [if_neg z01, zero_mul, sgn_zero]
  · rw [if_pos rfl, one_mul]

lemma aself {ι : Type*} (v : ι → ZMod 2) : v + v = 0 :=
  funext fun i => by show v i + v i = 0; exact CharTwo.add_self_eq_zero (v i)

lemma eq_of_add_zero {ι : Type*} {u v : ι → ZMod 2} (h : u + v = 0) : v = u := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  exact key _ _ this

lemma monoXY_eq (α : Fin n → ZMod 2) (b : QForm n) (x : Fin n ⊕ Pair n → ZMod 2) :
    monoXY α b x = sgn (∑ i, α i * x (Sum.inl i) + ∑ e, b e * x (Sum.inr e)) := by
  rw [sgn_add, sgn_sum, sgn_sum]
  simp only [monoXY, var]
  congr 1
  · apply Finset.prod_congr rfl; intro i _; exact ite_var _ _
  · apply Finset.prod_congr rfl; intro e _; exact ite_var _ _

lemma monoXY_mul (α α' : Fin n → ZMod 2) (b b' : QForm n) (x : Fin n ⊕ Pair n → ZMod 2) :
    monoXY α b x * monoXY α' b' x = monoXY (α + α') (b + b') x := by
  rw [monoXY_eq, monoXY_eq, monoXY_eq, ← sgn_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma monoXY_sum (α : Fin n → ZMod 2) (b : QForm n) :
    ∑ x : Fin n ⊕ Pair n → ZMod 2, monoXY α b x =
      if α = 0 ∧ b = 0 then (2 : ℝ) ^ (Fintype.card (Fin n ⊕ Pair n)) else 0 := by
  classical
  have h := charSum (Sum.elim α b)
  have e : ∀ x : Fin n ⊕ Pair n → ZMod 2, monoXY α b x =
      sgn (∑ v, Sum.elim α b v * x v) := by
    intro x; rw [monoXY_eq, Fintype.sum_sum_type]; rfl
  simp_rw [e]
  rw [h]
  congr 1
  apply propext
  constructor
  · intro hc
    refine ⟨funext fun i => ?_, funext fun e => ?_⟩
    · have := congrFun hc (Sum.inl i); simpa using this
    · have := congrFun hc (Sum.inr e); simpa using this
  · rintro ⟨rfl, rfl⟩
    funext v; cases v <;> rfl

lemma monoXY_orth (α α' : Fin n → ZMod 2) (b b' : QForm n) :
    ∑ x : Fin n ⊕ Pair n → ZMod 2, monoXY α b x * monoXY α' b' x =
      if α' = α ∧ b' = b then (2 : ℝ) ^ (Fintype.card (Fin n ⊕ Pair n)) else 0 := by
  simp_rw [monoXY_mul]
  rw [monoXY_sum]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨eq_of_add_zero h1, eq_of_add_zero h2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨aself _, aself _⟩

/-! ### Linear functionals given by a weight -/

noncomputable def ofWeight (w : CubeFn (Fin n ⊕ Pair n)) : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, f x * w x
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_assoc]

/-- weight with prescribed values on monomials -/
noncomputable def weightOf (val : (Fin n → ZMod 2) → QForm n → ℝ) : CubeFn (Fin n ⊕ Pair n) :=
  fun x => ((2 : ℝ) ^ (Fintype.card (Fin n ⊕ Pair n)))⁻¹ *
    ∑ α : Fin n → ZMod 2, ∑ b : QForm n, val α b * monoXY α b x

lemma ofWeight_mono (val : (Fin n → ZMod 2) → QForm n → ℝ) (α : Fin n → ZMod 2) (b : QForm n) :
    ofWeight (weightOf val) (monoXY α b) = val α b := by
  classical
  show ∑ x, monoXY α b x * weightOf val x = val α b
  simp only [weightOf, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ α' : Fin n → ZMod 2, ∑ x : Fin n ⊕ Pair n → ZMod 2, ∑ b' : QForm n,
      monoXY α b x * (((2 : ℝ) ^ (Fintype.card (Fin n ⊕ Pair n)))⁻¹ * (val α' b' * monoXY α' b' x))
      = ∑ b' : QForm n, ((2 : ℝ) ^ (Fintype.card (Fin n ⊕ Pair n)))⁻¹ * val α' b' *
          ∑ x : Fin n ⊕ Pair n → ZMod 2, monoXY α b x * monoXY α' b' x := by
    intro α'
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    ring
  simp_rw [this, monoXY_orth]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single b]
    · simp only [and_self, if_true]
      field_simp
    · intro b' _ hb; simp [hb]
    · simp
  · intro α' _ hα
    apply Finset.sum_eq_zero; intro b' _; simp [hα]
  · simp

/-! ### Rank facts -/

lemma polar_add (a a' : QForm n) : polar (a + a') = polar a + polar a' := by
  ext i j
  simp only [polar, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma rank_add_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h1 : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  unfold Matrix.rank
  calc Module.finrank (ZMod 2) (LinearMap.range (A + B).mulVecLin)
      ≤ Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono h1
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

lemma qrank_zero : qrank (0 : QForm n) = 0 := by
  have : polar (0 : QForm n) = 0 := by
    ext i j; simp only [polar, Pi.zero_apply, Matrix.zero_apply]; split_ifs <;> rfl
  unfold qrank; rw [this, Matrix.rank_zero]

lemma qrank_add_le (a a' : QForm n) : qrank (a + a') ≤ qrank a + qrank a' := by
  unfold qrank; rw [polar_add]; exact rank_add_le _ _

lemma qrank_single_le (e : Pair n) : qrank (Pi.single e (1 : ZMod 2) : QForm n) ≤ 2 := by
  classical
  have h : polar (Pi.single e (1 : ZMod 2) : QForm n) =
      Matrix.vecMulVec (Pi.single e.1.1 1) (Pi.single e.1.2 1) +
        Matrix.vecMulVec (Pi.single e.1.2 1) (Pi.single e.1.1 1) := by
    obtain ⟨⟨i, j⟩, hij⟩ := e
    ext a c
    simp only [polar, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_apply]
    by_cases h1 : a < c
    · rw [dif_pos h1]
      have : ¬ (a = j ∧ c = i) := by rintro ⟨rfl, rfl⟩; exact absurd (h1.trans hij) (lt_irrefl _)
      by_cases h2 : a = i ∧ c = j
      · obtain ⟨rfl, rfl⟩ := h2; simp; try exact fun h => absurd h (ne_of_gt h1)
      · have h3 : (⟨(a, c), h1⟩ : Pair n) ≠ ⟨(i, j), hij⟩ := by
          intro h; apply h2; simp [Subtype.ext_iff, Prod.ext_iff] at h; exact h
        rw [if_neg h3]
        simp only [not_and_or] at h2 this
        rcases h2 with h2 | h2 <;> rcases this with h4 | h4 <;>
          (simp [h2, h4]; try exact fun h => absurd h (ne_of_gt h1))
    · rw [dif_neg h1]
      by_cases h1' : c < a
      · rw [dif_pos h1']
        have : ¬ (a = i ∧ c = j) := by rintro ⟨rfl, rfl⟩; exact h1 hij
        by_cases h2 : a = j ∧ c = i
        · obtain ⟨rfl, rfl⟩ := h2; simp; try exact fun h => absurd h (ne_of_lt h1')
        · have h3 : (⟨(c, a), h1'⟩ : Pair n) ≠ ⟨(i, j), hij⟩ := by
            intro h; apply h2; simp [Subtype.ext_iff, Prod.ext_iff] at h; exact ⟨h.2, h.1⟩
          rw [if_neg h3]
          simp only [not_and_or] at h2 this
          rcases h2 with h2 | h2 <;> rcases this with h4 | h4 <;>
            (simp [h2, h4]; try exact fun h => absurd h (ne_of_lt h1'))
      · rw [dif_neg h1']
        have hac : a = c := le_antisymm (not_lt.1 h1') (not_lt.1 h1)
        subst hac
        have hne : i ≠ j := ne_of_lt hij
        by_cases h5 : a = i
        · subst h5; simp [hne]
        · simp [h5]
  unfold qrank
  rw [h]
  exact (rank_add_le _ _).trans (add_le_add (Matrix.rank_vecMulVec_le _ _)
    (Matrix.rank_vecMulVec_le _ _))

/-! ### Forms -/

lemma eval_add_form (a a' : QForm n) (xb : Fin n → ZMod 2) :
    QForm.eval (a + a') xb = QForm.eval a xb + QForm.eval a' xb := by
  simp only [QForm.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma eval_single (e : Pair n) (xb : Fin n → ZMod 2) :
    QForm.eval (Pi.single e (1 : ZMod 2) : QForm n) xb = xb e.1.1 * xb e.1.2 := by
  classical
  simp only [QForm.eval]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma eval_zero_form (xb : Fin n → ZMod 2) : QForm.eval (0 : QForm n) xb = 0 := by
  simp [QForm.eval]

lemma phaseExp_eq (α : Fin n → ZMod 2) (q : QForm n) :
    phaseExp α q = ((2 : ℝ) ^ n)⁻¹ * ∑ xb : Fin n → ZMod 2, sgn (dotProduct α xb) * sgn (QForm.eval q xb) := by
  unfold phaseExp
  congr 1
  apply Finset.sum_congr rfl; intro xb _
  rw [← sgn_add]; rfl

lemma comb_sum {X : Type*} [Fintype X] (f g h k l : X → ℝ) (c : ℝ) :
    c * ∑ x, f x - (1 / 2) * (c * ∑ x, g x + c * ∑ x, h x + c * ∑ x, k x - c * ∑ x, l x) =
      c * ∑ x, (f x - (1 / 2) * (g x + h x + k x - l x)) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end ForkA17

open ForkA17 in
theorem lemma17_proof (n : ℕ) (E : Finset (Pair n)) (C : Submodule (ZMod 2) (E → ZMod 2))
    (s : E → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (δ τ : ℝ) (hτ : 0 < τ) (hτδ : τ < δ / 64)
    (hrank : ∀ z ∈ C, z ≠ 0 → δ * n / 16 ≤ (qrank (formOf E z) : ℝ)) :
    ∃ L0 : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ,
      L0 1 = 1 ∧
      (∀ z ∈ C, ∀ f : CubeFn (Fin n ⊕ Pair n),
        L0 (f * monoXY 0 (formOf E z)) = signProd s z * L0 f) ∧
      (∀ (α : Fin n → ZMod 2) (b : QForm n), (qrank b : ℝ) ≤ τ * n →
        L0 (monoXY α b) = phaseExp α b) ∧
      ∀ (e : Pair n) (α : Fin n → ZMod 2) (b : QForm n),
        |L0 (monoXY α b * Ae e)| ≤ 3 * (2 : ℝ) ^ (-(τ * n / 2)) := by
  classical
  -- the space L of codeword forms
  let inL : QForm n → Prop := fun d => ∃ z ∈ C, formOf E z = d
  have formOf_add : ∀ z z' : E → ZMod 2, formOf E (z + z') = formOf E z + formOf E z' := by
    intro z z'; funext e; simp only [formOf, Pi.add_apply]; split_ifs <;> simp
  have formOf_zero : formOf E (0 : E → ZMod 2) = 0 := by
    funext e; simp only [formOf]; split_ifs <;> rfl
  have inL_zero : inL 0 := ⟨0, C.zero_mem, formOf_zero⟩
  have inL_add : ∀ d d', inL d → inL d' → inL (d + d') := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', C.add_mem hz hz', formOf_add z z'⟩
  -- the homomorphism β
  let β : QForm n → ℝ := fun a => signProd s (fun e : E => a e.1)
  have β_add : ∀ a a', β (a + a') = β a * β a' := by
    intro a a'
    simp only [β, signProd, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro e _
    simp only [Pi.add_apply]
    have hse : s e * s e = 1 := by rcases hs e with h | h <;> rw [h] <;> norm_num
    have key : ∀ u u' : ZMod 2, (if u + u' = 1 then s e else 1) =
        (if u = 1 then s e else 1) * (if u' = 1 then s e else 1) := by
      intro u u'
      rcases zcases u with rfl | rfl <;> rcases zcases u' with rfl | rfl <;>
        simp [hse, z01, z11]
    exact key _ _
  have β_zero : β 0 = 1 := by simp [β, signProd]
  have β_abs : ∀ a, |β a| = 1 := by
    intro a
    simp only [β, signProd, Finset.abs_prod]
    apply Finset.prod_eq_one; intro e _
    split_ifs
    · rcases hs e with h | h <;> rw [h] <;> norm_num
    · simp
  have β_form : ∀ z : E → ZMod 2, β (formOf E z) = signProd s z := by
    intro z; simp only [β]; congr 1; funext e; simp [formOf, e.2]
  -- uniqueness of low-rank representatives
  have uniq : ∀ r1 r2 : QForm n, inL (r1 + r2) → (qrank r1 : ℝ) ≤ τ * n →
      (qrank r2 : ℝ) ≤ τ * n → r1 = r2 := by
    intro r1 r2 hL h1 h2
    by_contra hne
    have hne' : r1 + r2 ≠ 0 := by
      intro h; apply hne
      exact (eq_of_add_zero h).symm
    obtain ⟨z, hz, hzf⟩ := hL
    have hz0 : z ≠ 0 := by rintro rfl; exact hne' (hzf ▸ formOf_zero)
    have hr := hrank z hz hz0
    rw [hzf] at hr
    have hadd : (qrank (r1 + r2) : ℝ) ≤ qrank r1 + qrank r2 := by
      exact_mod_cast qrank_add_le r1 r2
    have hδ : 0 < δ := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn0 : (n : ℝ) = 0 := by nlinarith
    have : n = 0 := by exact_mod_cast hn0
    subst this
    apply hne; funext e; exact (Fin.elim0 e.1.1)
  -- goodness and representatives
  let good : QForm n → Prop := fun b => ∃ r, inL (r + b) ∧ (qrank r : ℝ) ≤ τ * n
  let rep : QForm n → QForm n := fun b => if h : good b then Classical.choose h else 0
  have rep_spec : ∀ b, good b → inL (rep b + b) ∧ (qrank (rep b) : ℝ) ≤ τ * n := by
    intro b hb; simp only [rep, dif_pos hb]; exact Classical.choose_spec hb
  let Φ : QForm n → (Fin n → ZMod 2) → ℝ := fun b xb =>
    if good b then β (b + rep b) * sgn (QForm.eval (rep b) xb) else 0
  let val : (Fin n → ZMod 2) → QForm n → ℝ := fun α b =>
    ((2 : ℝ) ^ n)⁻¹ * ∑ xb : Fin n → ZMod 2, sgn (dotProduct α xb) * Φ b xb
  let L0 := ofWeight (weightOf val)
  have hL0 : ∀ α b, L0 (monoXY α b) = val α b := ofWeight_mono val
  -- shifting by an element of L
  have Φ_shift : ∀ b lam, inL lam → ∀ xb, Φ (b + lam) xb = β lam * Φ b xb := by
    intro b lam hlam xb
    have hgood : good (b + lam) ↔ good b := by
      constructor
      · rintro ⟨r, hr, hrk⟩
        refine ⟨r, ?_, hrk⟩
        have := inL_add _ _ hr hlam
        rwa [add_assoc, add_assoc, aself, add_zero] at this
      · rintro ⟨r, hr, hrk⟩
        refine ⟨r, ?_, hrk⟩
        have := inL_add _ _ hr hlam
        rwa [add_assoc] at this
    by_cases hb : good b
    · have hb' : good (b + lam) := hgood.2 hb
      have hrep : rep (b + lam) = rep b := by
        obtain ⟨h1, h1r⟩ := rep_spec _ hb'
        obtain ⟨h2, h2r⟩ := rep_spec _ hb
        apply uniq _ _ _ h1r h2r
        have := inL_add _ _ (inL_add _ _ h1 h2) hlam
        convert this using 1
        have e1 : rep (b + lam) + (b + lam) + (rep b + b) + lam =
            rep (b + lam) + rep b + (b + b) + (lam + lam) := by ring
        rw [e1, aself, aself, add_zero, add_zero]
      simp only [Φ, if_pos hb, if_pos hb', hrep]
      have : b + lam + rep b = lam + (b + rep b) := by ring
      rw [this, β_add]; ring
    · have hb' : ¬ good (b + lam) := fun h => hb (hgood.1 h)
      simp only [Φ, if_neg hb, if_neg hb', mul_zero]
  have val_shift : ∀ α b lam, inL lam → val α (b + lam) = β lam * val α b := by
    intro α b lam hlam
    simp only [val, Φ_shift b lam hlam, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro xb _; ring
  -- low rank values
  have good_of_low : ∀ b : QForm n, (qrank b : ℝ) ≤ τ * n → good b ∧ rep b = b := by
    intro b hb
    have hg : good b := ⟨b, by rw [aself]; exact inL_zero, hb⟩
    refine ⟨hg, ?_⟩
    obtain ⟨h1, h1r⟩ := rep_spec b hg
    exact uniq _ _ h1 h1r hb
  have val_low : ∀ α b, (qrank b : ℝ) ≤ τ * n → val α b = phaseExp α b := by
    intro α b hb
    obtain ⟨hg, hr⟩ := good_of_low b hb
    rw [phaseExp_eq]
    simp only [val, Φ, if_pos hg, hr, aself, β_zero, one_mul]
  refine ⟨L0, ?_, ?_, ?_, ?_⟩
  · -- property 1
    have h1 : (1 : CubeFn (Fin n ⊕ Pair n)) = monoXY 0 0 := by
      funext x; simp [monoXY]
    rw [h1, hL0, val_low 0 0 (by rw [qrank_zero]; push_cast; positivity)]
    rw [phaseExp_eq]
    simp [sgn_zero, eval_zero_form]
  · -- property 2
    intro z hz f
    have hlam : inL (formOf E z) := ⟨z, hz, rfl⟩
    show ∑ x, (f x * monoXY 0 (formOf E z) x) * weightOf val x =
      signProd s z * ∑ x, f x * weightOf val x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    have key : monoXY 0 (formOf E z) x * weightOf val x = β (formOf E z) * weightOf val x := by
      simp only [weightOf, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      have : ∀ b : QForm n, monoXY 0 (formOf E z) x * (((2 : ℝ) ^ Fintype.card (Fin n ⊕ Pair n))⁻¹ *
          (val α b * monoXY α b x)) = ((2 : ℝ) ^ Fintype.card (Fin n ⊕ Pair n))⁻¹ *
          (val α b * monoXY α (b + formOf E z) x) := by
        intro b
        have hm : monoXY α (b + formOf E z) x = monoXY 0 (formOf E z) x * monoXY α b x := by
          rw [monoXY_mul, zero_add, add_comm]
        rw [hm]; ring
      simp_rw [this]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (formOf E z))]
      apply Finset.sum_congr rfl; intro b _
      simp only [Equiv.coe_addRight]
      rw [add_assoc, aself, add_zero, val_shift α b _ hlam]
      ring
    rw [mul_assoc, key, β_form]; ring
  · -- property 3
    intro α b hb
    rw [hL0, val_low α b hb]
  · -- property 4
    intro e α b
    set i := e.1.1
    set j := e.1.2
    let δe : QForm n := Pi.single e 1
    let δi : Fin n → ZMod 2 := Pi.single i 1
    let δj : Fin n → ZMod 2 := Pi.single j 1
    have hfun : monoXY α b * Ae e = monoXY α (b + δe) - (1 / 2 : ℝ) • (monoXY α b +
        monoXY (α + δi) b + monoXY (α + δj) b - monoXY (α + δi + δj) b) := by
      funext x
      have hY : monoXY 0 δe x = var (Sum.inr e : Fin n ⊕ Pair n) x := by
        rw [monoXY_eq]; simp [δe, Pi.single_apply, var, sgn]
      have hXi : monoXY δi 0 x = var (Sum.inl i : Fin n ⊕ Pair n) x := by
        rw [monoXY_eq]; simp [δi, Pi.single_apply, var, sgn]
      have hXj : monoXY δj 0 x = var (Sum.inl j : Fin n ⊕ Pair n) x := by
        rw [monoXY_eq]; simp [δj, Pi.single_apply, var, sgn]
      have m1 : monoXY α (b + δe) x = monoXY α b x * monoXY 0 δe x := by
        rw [monoXY_mul, add_zero]
      have m2 : monoXY (α + δi) b x = monoXY α b x * monoXY δi 0 x := by
        rw [monoXY_mul, add_zero]
      have m3 : monoXY (α + δj) b x = monoXY α b x * monoXY δj 0 x := by
        rw [monoXY_mul, add_zero]
      have m4 : monoXY (α + δi + δj) b x = monoXY α b x * monoXY δi 0 x * monoXY δj 0 x := by
        rw [monoXY_mul, monoXY_mul, add_zero, add_zero]
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [m1, m2, m3, m4, hY, hXi, hXj]
      simp only [Ae, omegaAND]
      ring
    have hval_d : ∀ (α' : Fin n → ZMod 2) (k : Fin n) (xb : Fin n → ZMod 2),
        sgn (dotProduct (α' + Pi.single k 1) xb) = sgn (dotProduct α' xb) * sgn (xb k) := by
      intro α' k xb
      rw [add_dotProduct, sgn_add]
      congr 2
      simp [dotProduct, Pi.single_apply]
    have hω : ∀ xb : Fin n → ZMod 2,
        (1 + sgn (xb i) + sgn (xb j) - sgn (xb i) * sgn (xb j)) / 2 = sgn (xb i * xb j) := by
      intro xb
      generalize xb i = u; generalize xb j = u'
      rcases zcases u with rfl | rfl <;> rcases zcases u' with rfl | rfl <;>
        simp [sgn_zero, sgn_one] <;> norm_num
    have hD : L0 (monoXY α b * Ae e) = ((2 : ℝ) ^ n)⁻¹ * ∑ xb : Fin n → ZMod 2,
        sgn (dotProduct α xb) * (Φ (b + δe) xb - sgn (xb i * xb j) * Φ b xb) := by
      rw [hfun, map_sub, map_smul, map_sub, map_add, map_add, hL0, hL0, hL0, hL0, hL0,
        smul_eq_mul]
      simp only [val]
      rw [comb_sum]
      congr 1
      apply Finset.sum_congr rfl; intro xb _
      have h1 := hval_d α i xb
      have h2 := hval_d α j xb
      have h3 := hval_d (α + δi) j xb
      simp only [δi, δj] at *
      rw [h1, h2, h3, h1, ← hω xb]
      ring
    -- notation
    have hT : ∀ (c : ℝ) (q : QForm n), ((2 : ℝ) ^ n)⁻¹ * ∑ xb : Fin n → ZMod 2,
        sgn (dotProduct α xb) * (c * sgn (QForm.eval q xb)) = c * phaseExp α q := by
      intro c q
      rw [phaseExp_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro xb _; ring
    have hsgnδ : ∀ (r : QForm n) (xb : Fin n → ZMod 2),
        sgn (xb i * xb j) * sgn (QForm.eval r xb) = sgn (QForm.eval (δe + r) xb) := by
      intro r xb
      rw [eval_add_form, sgn_add]
      simp only [δe, eval_single]
      rfl
    have bnd : ∀ (q : QForm n) (y : ℝ), y ≤ qrank q → |phaseExp α q| ≤ (2 : ℝ) ^ (-(y / 2)) := by
      intro q y hy
      refine (lemma_18 n q α).trans ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
    have hpow : (2 : ℝ) ^ (-((τ * n - 2) / 2)) = 2 * (2 : ℝ) ^ (-(τ * n / 2)) := by
      rw [show -((τ * n - 2) / 2) = 1 + -(τ * n / 2) by ring, Real.rpow_add (by norm_num),
        Real.rpow_one]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(τ * n / 2)) := by positivity
    have hδe2 : ∀ r : QForm n, (qrank (r + δe) : ℝ) ≤ qrank r + 2 := by
      intro r
      have := qrank_add_le r δe
      have h2 : qrank δe ≤ 2 := qrank_single_le e
      have : qrank (r + δe) ≤ qrank r + 2 := by omega
      exact_mod_cast this
    rw [hD]
    by_cases hg : good b <;> by_cases hg' : good (b + δe)
    · -- both good
      obtain ⟨hr1, hr1k⟩ := rep_spec b hg
      obtain ⟨hr2, hr2k⟩ := rep_spec (b + δe) hg'
      simp only [Φ, if_pos hg, if_pos hg']
      generalize rep b = r at hr1 hr1k ⊢
      generalize rep (b + δe) = r' at hr2 hr2k ⊢
      have hsum : inL ((δe + r) + r') := by
        have := inL_add _ _ hr1 hr2
        convert this using 1
        have : r + b + (r' + (b + δe)) = (δe + r) + r' + (b + b) := by ring
        rw [this, aself, add_zero]
      have hexp : ∀ xb : Fin n → ZMod 2,
          sgn (dotProduct α xb) * (β (b + δe + r') * sgn (QForm.eval r' xb) -
            sgn (xb i * xb j) * (β (b + r) * sgn (QForm.eval r xb))) =
          sgn (dotProduct α xb) * (β (b + δe + r') * sgn (QForm.eval r' xb)) -
            sgn (dotProduct α xb) * (β (b + r) * sgn (QForm.eval (δe + r) xb)) := by
        intro xb; rw [← hsgnδ]; ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, mul_sub, hT, hT]
      by_cases hrr : r' = δe + r
      · rw [hrr]
        have : b + δe + (δe + r) = b + r := by
          have : b + δe + (δe + r) = b + r + (δe + δe) := by ring
          rw [this, aself, add_zero]
        rw [this, sub_self, abs_zero]; positivity
      · have hlow1 : τ * n < qrank (δe + r) := by
          by_contra h
          push Not at h
          exact hrr (uniq _ _ hsum h hr2k).symm
        have hlow2 : τ * n < qrank (r' + δe) := by
          by_contra h
          push Not at h
          have hs2 : inL ((r' + δe) + r) := by
            convert hsum using 1; ring
          have := uniq _ _ hs2 h hr1k
          apply hrr
          rw [← this]
          have : r' + δe + δe = r' + (δe + δe) := by ring
          rw [add_comm δe (r' + δe), this, aself, add_zero]
        have hr' : τ * n - 2 ≤ qrank r' := by linarith [hδe2 r']
        have b1 := bnd r' _ hr'
        have b2 := bnd (δe + r) _ hlow1.le
        rw [hpow] at b1
        calc |β (b + δe + r') * phaseExp α r' - β (b + r) * phaseExp α (δe + r)|
            ≤ |β (b + δe + r') * phaseExp α r'| + |β (b + r) * phaseExp α (δe + r)| :=
              abs_sub _ _
          _ = |phaseExp α r'| + |phaseExp α (δe + r)| := by
              rw [abs_mul, abs_mul, β_abs, β_abs, one_mul, one_mul]
          _ ≤ 2 * (2 : ℝ) ^ (-(τ * n / 2)) + (2 : ℝ) ^ (-(τ * n / 2)) := add_le_add b1 b2
          _ = 3 * (2 : ℝ) ^ (-(τ * n / 2)) := by ring
    · -- only b good
      obtain ⟨hr1, hr1k⟩ := rep_spec b hg
      simp only [Φ, if_pos hg, if_neg hg', zero_sub]
      generalize rep b = r at hr1 hr1k ⊢
      have hexp : ∀ xb : Fin n → ZMod 2,
          sgn (dotProduct α xb) * -(sgn (xb i * xb j) * (β (b + r) * sgn (QForm.eval r xb))) =
          sgn (dotProduct α xb) * ((-β (b + r)) * sgn (QForm.eval (δe + r) xb)) := by
        intro xb; rw [← hsgnδ]; ring
      simp_rw [hexp]
      rw [hT]
      have hlow : τ * n < qrank (δe + r) := by
        by_contra h
        push Not at h
        apply hg'
        refine ⟨δe + r, ?_, h⟩
        convert hr1 using 1
        have : δe + r + (b + δe) = r + b + (δe + δe) := by ring
        rw [this, aself, add_zero]
      have b2 := bnd (δe + r) _ hlow.le
      rw [abs_mul, abs_neg, β_abs, one_mul]
      linarith
    · -- only b + δe good
      obtain ⟨hr2, hr2k⟩ := rep_spec (b + δe) hg'
      simp only [Φ, if_neg hg, if_pos hg', mul_zero, sub_zero]
      generalize rep (b + δe) = r' at hr2 hr2k ⊢
      rw [hT]
      have hlow : τ * n < qrank (r' + δe) := by
        by_contra h
        push Not at h
        apply hg
        refine ⟨r' + δe, ?_, h⟩
        convert hr2 using 1; ring
      have hr' : τ * n - 2 ≤ qrank r' := by linarith [hδe2 r']
      have b1 := bnd r' _ hr'
      rw [hpow] at b1
      rw [abs_mul, β_abs, one_mul]
      linarith
    · simp only [Φ, if_neg hg, if_neg hg', mul_zero, sub_zero, Finset.sum_const_zero,
        abs_zero]
      positivity

end SATotalCoeffLB

open SATotalCoeffLB in
theorem solution (n : ℕ) (E : Finset (Pair n)) (C : Submodule (ZMod 2) (E → ZMod 2))
    (s : E → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (δ τ : ℝ) (hτ : 0 < τ) (hτδ : τ < δ / 64)
    (hrank : ∀ z ∈ C, z ≠ 0 → δ * n / 16 ≤ (qrank (formOf E z) : ℝ)) :
    ∃ L0 : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ,
      L0 1 = 1 ∧
      (∀ z ∈ C, ∀ f : CubeFn (Fin n ⊕ Pair n),
        L0 (f * monoXY 0 (formOf E z)) = signProd s z * L0 f) ∧
      (∀ (α : Fin n → ZMod 2) (b : QForm n), (qrank b : ℝ) ≤ τ * n →
        L0 (monoXY α b) = phaseExp α b) ∧
      ∀ (e : Pair n) (α : Fin n → ZMod 2) (b : QForm n),
        |L0 (monoXY α b * Ae e)| ≤ 3 * (2 : ℝ) ^ (-(τ * n / 2)) :=
  lemma17_proof n E C s hs δ τ hτ hτδ hrank
