-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.pbT_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:34.657415+00:00
-- url     : https://prove2.me/submissions/5cf0ffc2-3dd3-4532-9283-18fd149597fb

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Theorems.hex_53.hex_eb.Thm_GlobalTheory_KS_AdjDlog_pbT_pbT
import Theorems.hex_30.hex_20.Thm_GlobalTheory_KS_AdjDlog_app_eq_pbT
import Theorems.hex_63.hex_89.Thm_GlobalTheory_KS_AdjDlog_transl_preimage
import Theorems.hex_c0.hex_2e.Thm_GlobalTheory_KS_InvField_pbT_pbT
import Theorems.hex_69.hex_4f.Thm_GlobalTheory_KS_InvHom_pbT_pbT
import Theorems.hex_d6.hex_96.Thm_GlobalTheory_KS_pbT_add
import Theorems.hex_6c.hex_46.Thm_GlobalTheory_KS_pbT_constFn
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_KS_pbT_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {K : Type} [Field K] (A : Over (Sp K))
variable [GrpObj A]
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution {v : epsR K ⟶ A} (hv : IsTangent v) {dd} (hd : IsInvDer v dd) (f : A ⟶ A) (W O : A.left.Opens)
    (h : O ≤ f.left ⁻¹ᵁ W) (s : Γ(A.left, W)) :
    pbT ((fst (epsR K) A ≫ v) * (snd (epsR K) A ≫ f)).left s ((snd (epsR K) A).left ⁻¹ᵁ O) =
      ((snd (epsR K) A).left.app O).hom (pbT f.left s O) +
        eF A _ * ((snd (epsR K) A).left.app O).hom (pbT f.left (dd W s) O) := by
  have e₁ : (epsR K ◁ f).left ≫ (snd (epsR K) A).left = (snd (epsR K) A).left ≫ f.left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  have e₂ : (epsR K ◁ f).left ≫ (fst (epsR K) A).left = (fst (epsR K) A).left := by
    rw [← Over.comp_left, whiskerLeft_fst]
  have e₃ : (epsR K ◁ f).left ≫ ((fst (epsR K) A ≫ v) * snd (epsR K) A).left =
      ((fst (epsR K) A ≫ v) * (snd (epsR K) A ≫ f)).left := by
    rw [← Over.comp_left, MonObj.comp_mul, whiskerLeft_snd, whiskerLeft_fst_assoc]
  have l₁ : (snd (epsR K) A).left ⁻¹ᵁ O ≤ (epsR K ◁ f).left ⁻¹ᵁ (snd (epsR K) A).left ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, e₁]
    exact (snd (epsR K) A).left.preimage_mono h
  have l₂ : (snd (epsR K) A).left ⁻¹ᵁ W ≤ ((fst (epsR K) A ≫ v) * snd (epsR K) A).left ⁻¹ᵁ W := by
    have := transl_preimage A hv (𝟙 A) W
    rw [Category.comp_id] at this
    rw [this]; exact le_rfl
  have e := congrArg (fun F => pbT (epsR K ◁ f).left F ((snd (epsR K) A).left ⁻¹ᵁ O)) (hd W s)
  simp only [pbT_add, pbT_mul] at e
  rw [pbT_pbT _ _ l₂ l₁, pbT_pbT _ _ le_rfl l₁, pbT_pbT _ _ le_rfl l₁, e₃, e₁] at e
  rw [e, app_eq_pbT, app_eq_pbT, pbT_pbT _ _ h le_rfl, pbT_pbT _ _ h le_rfl]
  congr 2
  refine (pbT_constFn (R := DualNumber K) _ _ l₁ _).trans ?_
  exact congrArg (fun q => constFn (R := DualNumber K) q _ DualNumber.eps) e₂
end GlobalTheory.KS.AdjDlog
