-- Prove2me | solution 1 for GlobalTheory.ArcRigidity.exists_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:45:12.364493+00:00
-- url     : https://prove2.me/submissions/b51a7c19-52bc-47a3-8439-ff8b606dfe3a

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsOpenImmersionJKPowerSeries
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_61.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLetterRingBaseChange
import Definitions.hex_d7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChange
import Definitions.hex_b7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFrameChangeByConstants
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsFramedPointOfArcBaseChange
import Definitions.hex_d0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointEqOfModelsOverBaseStatement
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Definitions.hex_28.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BcRigidAtOfIntModel
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcRigidity
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ArcRigidity
theorem _root_.solution (T : CDVR) {ϖ : T.V} (h : Irreducible ϖ) (y : T.Fr) :
    ∃ (v : T.V) (n : ℕ), y * algebraMap T.V T.Fr ϖ ^ n = algebraMap T.V T.Fr v := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors T.V) y
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero s.2) h
  exact ⟨a * u, n, by rw [← map_pow, ← hu, map_mul, ← mul_assoc, hs, map_mul]⟩
end GlobalTheory.ArcRigidity
