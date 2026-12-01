-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_isGLRep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T23:40:53.67706+00:00
-- url     : https://prove2.me/submissions/066990c7-9bed-4dba-a6ae-2ab295c5abb5

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {F : Type} [Field F] {N m m' k : ℕ} (LL : Letters (Fin N)) (S T : Set (Fin N)) (e : Fin m → Fin k)
  (e' : Fin m' → Fin k)
section OpAll
open MvPolynomial

section OpAux
variable {F σ : Type} [Field F] [DecidableEq σ]

noncomputable def opXD (A B : σ) : Module.End F (MvPolynomial σ F) :=
  (LinearMap.mulLeft F (X A)) ∘ₗ (pderiv B).toLinearMap

theorem opXD_apply (A B : σ) (p : MvPolynomial σ F) : opXD A B p = X A * pderiv B p := rfl

theorem pderiv_comm_aux (B D : σ) (p : MvPolynomial σ F) :
    (pderiv B : Derivation F (MvPolynomial σ F) (MvPolynomial σ F))
        ((pderiv D : Derivation F (MvPolynomial σ F) (MvPolynomial σ F)) p) =
      (pderiv D : Derivation F (MvPolynomial σ F) (MvPolynomial σ F))
        ((pderiv B : Derivation F (MvPolynomial σ F) (MvPolynomial σ F)) p) := by
  have h : ⁅(pderiv B : Derivation F (MvPolynomial σ F) (MvPolynomial σ F)),
      (pderiv D : Derivation F (MvPolynomial σ F) (MvPolynomial σ F))⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X]
    simp only [Pi.single_apply, Derivation.zero_apply]
    split_ifs <;> simp
  have := congrArg (fun d : Derivation F (MvPolynomial σ F) (MvPolynomial σ F) => d p) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  exact sub_eq_zero.1 this

theorem opXD_comm (A B C D : σ) :
    opXD A B * opXD C D - opXD C D * opXD A B =
      (if B = C then opXD A D else 0) - (if D = A then opXD C B else (0 : Module.End F (MvPolynomial σ F))) := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, opXD_apply, pderiv_mul, pderiv_X]
  rw [pderiv_comm_aux B D p]
  by_cases h1 : B = C <;> by_cases h2 : D = A
  · subst h1; subst h2; simp [opXD_apply]; ring
  · subst h1; simp [opXD_apply, Pi.single_apply, h2]; ring
  · subst h2; simp [opXD_apply, Pi.single_apply, h1, Ne.symm h1]; ring
  · simp [opXD_apply, Pi.single_apply, h1, h2, Ne.symm h1, Ne.symm h2]; ring

end OpAux

theorem gl_comm_aux {F : Type} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N))
    (e : Fin m → Fin k) (he : Function.Injective e) (a b c d : Fin m) :
    glOpsE F LL S e a b * glOpsE F LL S e c d - glOpsE F LL S e c d * glOpsE F LL S e a b =
      (if b = c then glOpsE F LL S e a d else 0) - (if d = a then glOpsE F LL S e c b else 0) := by
  classical
  let t : Fin N → Fin m → Fin m → Module.End F (MvPolynomial (Fin N × Fin k) F) := fun l x y =>
    if LL.vec l then opXD (l, e x) (l, e y) else -opXD (l, e y) (l, e x)
  let G : Fin N → Fin m → Fin m → Module.End F (MvPolynomial (Fin N × Fin k) F) := fun l x y =>
    if l ∈ S then t l x y else 0
  have hE : ∀ x y, glOpsE F LL S e x y = ∑ l, G l x y := by
    intro x y; unfold glOpsE; rfl
  have hC : ∀ l l', t l a b * t l' c d - t l' c d * t l a b =
      if l = l' then ((if b = c then t l a d else 0) - (if d = a then t l c b else 0)) else 0 := by
    intro l l'
    by_cases hl : l = l'
    · subst hl
      by_cases hv : LL.vec l
      · simp only [t, hv, if_true, opXD_comm, Prod.mk.injEq, true_and, he.eq_iff]
      · simp only [t, hv, Bool.false_eq_true, if_false, if_true, neg_mul, mul_neg, neg_neg, opXD_comm,
          Prod.mk.injEq, true_and, he.eq_iff]
        by_cases h1 : a = d <;> by_cases h2 : c = b <;>
          simp [h1, h2, eq_comm (a := d), eq_comm (a := b)] <;> abel
    · rw [if_neg hl]
      have h0 : ∀ x y z w : Fin k, opXD (F := F) (l, x) (l, y) * opXD (l', z) (l', w) -
          opXD (l', z) (l', w) * opXD (l, x) (l, y) = 0 := by
        intro x y z w
        rw [opXD_comm]
        simp [Prod.mk.injEq, hl, Ne.symm hl]
      have h0' : ∀ x y z w : Fin k, opXD (F := F) (l, x) (l, y) * opXD (l', z) (l', w) =
          opXD (l', z) (l', w) * opXD (l, x) (l, y) := fun x y z w => sub_eq_zero.1 (h0 x y z w)
      by_cases hv : LL.vec l <;> by_cases hv' : LL.vec l' <;>
        simp only [t, hv, hv', Bool.false_eq_true, if_true, if_false, neg_mul, mul_neg, neg_neg, h0', sub_self,
          neg_sub_neg, sub_neg_eq_add, neg_add_cancel, add_neg_cancel]
  have hGC : ∀ l l', G l a b * G l' c d - G l' c d * G l a b =
      if l = l' then ((if b = c then G l a d else 0) - (if d = a then G l c b else 0)) else 0 := by
    intro l l'
    by_cases hS : l ∈ S <;> by_cases hS' : l' ∈ S
    · simp only [G, hS, hS', if_true]; exact hC l l'
    · have : l ≠ l' := fun h => hS' (h ▸ hS)
      simp [G, hS, hS', this]
    · have : l ≠ l' := fun h => hS (h ▸ hS')
      simp [G, hS, hS', this]
    · simp only [G, hS, hS', if_false, mul_zero, zero_mul, sub_zero]
      split_ifs <;> simp
  rw [hE, hE, hE, hE, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => G i c d * G j a b),
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hGC, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h1 : b = c <;> by_cases h2 : d = a <;> simp [h1, h2, Finset.sum_sub_distrib]

theorem opXD_mem_aux {F σ : Type} [Field F] [DecidableEq σ] (A B : σ) (D : ℕ) (y : MvPolynomial σ F)
    (hy : y ∈ restrictTotalDegree σ F D) : opXD A B y ∈ restrictTotalDegree σ F D := by
  rw [mem_restrictTotalDegree] at hy
  rw [← sum_homogeneousComponent y, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mem_restrictTotalDegree, opXD_apply]
  have hi' : i ≤ D := by have := Finset.mem_range.1 hi; omega
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have h := homogeneousComponent_isHomogeneous 0 y
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
    rw [h, pderiv_C, mul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · have h := (isHomogeneous_X F A).mul ((homogeneousComponent_isHomogeneous i y).pderiv (i := B))
    have : 1 + (i - 1) = i := by omega
    rw [this] at h
    exact h.totalDegree_le.trans hi'

open Classical in
theorem glE_apply_aux {F : Type} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N))
    (e : Fin m → Fin k) (x y : Fin m) (p : MvPolynomial (Fin N × Fin k) F) :
    glOpsE F LL S e x y p = ∑ l, (if l ∈ S then (if LL.vec l then opXD (l, e x) (l, e y) p
      else -opXD (l, e y) (l, e x) p) else 0) := by
  classical
  unfold glOpsE
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp_all <;> rfl
end OpAll
theorem solution (he : Function.Injective e) : IsGLRep (glOpsE F LL S e) := by
  classical
  refine ⟨fun a b c d => gl_comm_aux LL S e he a b c d, fun x => ?_, ?_⟩
  · refine ⟨restrictTotalDegree (Fin N × Fin k) F x.totalDegree,
      Submodule.finiteDimensional_of_le (restrictTotalDegree_le_restrictDegree (Fin N × Fin k) F _),
      (mem_restrictTotalDegree _ _ _).2 le_rfl, fun a b y hy => ?_⟩
    rw [glE_apply_aux]
    refine Submodule.sum_mem _ fun l _ => ?_
    split_ifs
    · exact opXD_mem_aux _ _ _ _ hy
    · exact Submodule.neg_mem _ (opXD_mem_aux _ _ _ _ hy)
    · exact Submodule.zero_mem _
  · rw [eq_top_iff]
    intro p _
    induction p using MvPolynomial.induction_on' with
    | monomial u r =>
      let μ : Fin m → ℤ := fun a => ∑ l, if l ∈ S then (if LL.vec l then (u (l, e a) : ℤ) else -(u (l, e a) : ℤ)) else 0
      refine Submodule.mem_iSup_of_mem μ ?_
      simp only [weightSp, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply]
      intro a
      rw [glE_apply_aux, sub_eq_zero]
      simp only [opXD_apply, X_mul_pderiv_monomial, μ]
      push_cast
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp [nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
    | add p q hp hq => exact Submodule.add_mem _ (hp trivial) (hq trivial)

