-- Prove2me | solution 1 for GlobalTheory.KeyOriginBC.reduce_sub_glue_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:14.827214+00:00
-- url     : https://prove2.me/submissions/4d9baa89-040c-4ff9-a9d3-4fa6ff89d60f

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Theorems.hex_45.hex_76.Thm_GlobalTheory_KeyOriginBC_reduce_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
theorem _root_.solution {T O : Type} [CommRing T] [CommRing O] [IsLocalRing O] [Algebra T O] [Algebra T[X] O]
  [IsScalarTower T T[X] O]
  {A A₁ : Type} [CommRing A] [CommRing A₁] (f : A →+* A₁) (i : A →+* T) (i₁ : A₁ →+* T)
  (EA : Type) [CommRing EA] [Algebra A[X] EA] [Algebra A EA] [IsScalarTower A A[X] EA]
  (QA : Ideal EA) [QA.IsPrime] (jA : Localization.AtPrime QA →+* O)
  (hcomp : i₁.comp f = i)
  (hj : jA.comp (algebraMap A[X] (Localization.AtPrime QA)) =
      (algebraMap T[X] O).comp (Polynomial.mapRingHom i))
  (ρ : Localization.AtPrime QA →+* A)
  (hρA : ρ.comp (algebraMap A (Localization.AtPrime QA)) = RingHom.id A)
  (hρX : ρ (algebraMap A[X] (Localization.AtPrime QA) Polynomial.X) = 0)
  (hρmod : ∀ x : Localization.AtPrime QA,
      algebraMap T O (i (ρ x)) - jA x ∈ Ideal.span {algebraMap T[X] O Polynomial.X}) :
    ∀ z : Ext f EA, algebraMap T O (i₁ (reduce f EA QA ρ hρA hρX z)) -
      glue f i i₁ EA QA jA hcomp hj z ∈ Ideal.span {algebraMap T[X] O Polynomial.X} := by
  intro z
  set I := Ideal.span {algebraMap T[X] O Polynomial.X}
  rw [← Ideal.Quotient.eq]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p x =>
    rw [reduce_tmul, glue_tmul]
    simp only [map_mul]
    have h2 : Ideal.Quotient.mk I (algebraMap T O (i₁ (f (ρ (algebraMap EA (Localization.AtPrime QA) x))))) =
        Ideal.Quotient.mk I (jA (algebraMap EA (Localization.AtPrime QA) x)) := by
      rw [Ideal.Quotient.eq, ← RingHom.comp_apply i₁ f, hcomp]; exact hρmod _
    have h1 : Ideal.Quotient.mk I (algebraMap T O (i₁ (Polynomial.eval 0 (show A₁[X] from p)))) =
        Ideal.Quotient.mk I (algebraMap T[X] O (Polynomial.map i₁ p)) := by
      rw [Ideal.Quotient.eq]
      obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := Polynomial.map i₁ (show A₁[X] from p))
      have he : i₁ (Polynomial.eval 0 (show A₁[X] from p)) = Polynomial.eval 0 (Polynomial.map i₁ (show A₁[X] from p)) := by
        rw [Polynomial.eval_map, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval₂_at_zero]
      rw [he, IsScalarTower.algebraMap_apply T T[X] O, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, ← map_sub, ← neg_sub, ← Polynomial.coeff_zero_eq_eval_zero, hr, map_neg, map_mul]
      exact I.neg_mem_iff.2 (I.mul_mem_right _ (Ideal.subset_span rfl))
    rw [h1, h2]
  | add x y hx hy => simp only [map_add, hx, hy]
end GlobalTheory.KeyOriginBC
