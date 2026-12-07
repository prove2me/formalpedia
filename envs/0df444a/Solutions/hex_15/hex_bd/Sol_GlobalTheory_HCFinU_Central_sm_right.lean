-- Prove2me | solution 1 for GlobalTheory.HCFinU.Central.sm_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:14.423996+00:00
-- url     : https://prove2.me/submissions/4f98f626-f118-4862-950e-e0d59f1aafcc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_98.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmMulRightOfIsCMExt
import Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActionIterateMatchesDifferential
import Theorems.hex_fe.hex_96.Thm_GlobalTheory_HCFinU_Central_der_right
import Theorems.hex_39.hex_00.Thm_GlobalTheory_HCFinU_Central_conj_bar
import Theorems.hex_b3.hex_c4.Thm_GlobalTheory_HCFinU_Central_expMap_eq
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCFinU GlobalTheory.HCFinU.Central
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.SmoothForms GlobalTheory.Dec
open scoped ContDiff
variable {n : ℕ} {ε : Fin n → Bool} {G : Type} [Group G]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.HCFinU.Central
theorem _root_.solution (ι : UJ ε →* G) {a : G} {k : UJ ε} (hk : ∀ h, ι h * a = a * ι (k⁻¹ * h * k)) {ψ : G → ℂ}
    (hψ : Sm (expMap (lieJ ε).subtype (sec ι)) ψ) : Sm (expMap (lieJ ε).subtype (sec ι)) fun x => ψ (x * a) := by
  intro g
  let A : lieJ ε →ₗ[ℝ] lieJ ε :=
    ((LinearMap.mulRight ℝ (uMat k)) ∘ₗ (LinearMap.mulLeft ℝ (uMat k⁻¹))).restrict fun X hX =>
      (inG_iff (uMat k⁻¹ * X * uMat k)).2 (by
        rw [barJ_apply, conj_bar, ← barJ_apply, (inG_iff X).1 hX, mul_neg, neg_mul])
  have := (hψ (g * a)).comp (LinearMap.toContinuousLinearMap A).contDiff
  convert this using 2 with X
  have h1 := expMap_eq ι X 1
  have h2 := expMap_eq ι (A X) 1
  rw [one_smul] at h1 h2
  change ψ (g * expMap (lieJ ε).subtype (sec ι) X * a) = ψ (g * a * expMap (lieJ ε).subtype (sec ι) (A X))
  rw [h1, h2, mul_assoc, mul_assoc, der_right ι hk X.2]
  rfl
end GlobalTheory.HCFinU.Central
