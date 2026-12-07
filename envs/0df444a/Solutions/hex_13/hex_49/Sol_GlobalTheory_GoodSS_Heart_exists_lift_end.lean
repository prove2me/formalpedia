-- Prove2me | solution 1 for GlobalTheory.GoodSS.Heart.exists_lift_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:22.745374+00:00
-- url     : https://prove2.me/submissions/3389b4a6-cc67-48ca-a03a-d819cd3b449f

import Mathlib
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_e7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSetStatement
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeOperatorsRationalFormsCommuteStatement
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentFormsIntermediateFieldStatement
import Definitions.hex_c7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexHeckeConjugatePlacePeterssonAdjointStatement
import Definitions.hex_85.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinpolySeparableOfComplexNormalReadingStatement
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorFormsIdempotentStatement
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKsFormOfAlgebraicFormsIsoStatement
import Definitions.hex_0f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalIntertwine
import Definitions.hex_37.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCommutationRealExpansion
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw Formalism.IndefR.NX
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GoodSS GlobalTheory.GoodSS.Heart
namespace GlobalTheory.GoodSS.Heart
theorem _root_.solution {H X : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup X] [Module ℂ X]
    (e : H →ₗ[ℂ] X) (he : Function.Injective e) (A : X →ₗ[ℂ] X) (h : ∀ x, ∃ x', e x' = A (e x)) :
    ∃ S : Module.End ℂ H, ∀ x, e (S x) = A (e x) := by
  have hr : ∀ x, (A ∘ₗ e) x ∈ LinearMap.range e := fun x => by
    obtain ⟨x', hx'⟩ := h x
    exact ⟨x', hx'⟩
  refine ⟨(LinearEquiv.ofInjective e he).symm.toLinearMap ∘ₗ (A ∘ₗ e).codRestrict (LinearMap.range e) hr,
    fun x => ?_⟩
  have h1 := LinearEquiv.ofInjective_apply e (h := he)
    ((LinearEquiv.ofInjective e he).symm ⟨(A ∘ₗ e) x, hr x⟩)
  rw [LinearEquiv.apply_symm_apply] at h1
  exact h1.symm
end GlobalTheory.GoodSS.Heart
