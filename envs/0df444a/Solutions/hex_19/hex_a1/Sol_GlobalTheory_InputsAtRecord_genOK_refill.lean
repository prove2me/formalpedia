-- Prove2me | solution 1 for GlobalTheory.InputsAtRecord.genOK_refill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T00:01:19.250106+00:00
-- url     : https://prove2.me/submissions/af5984e8-7b72-4a6e-97ac-b06afdd2c314

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharactersStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CombinedBoundForRunScalarsStatement
import Definitions.hex_ae.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsScalarWeightAuxiliaryFormOfRunConditionsStatement
import Definitions.hex_26.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGeneratorsStatement
import Definitions.hex_00.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunHypothesesFormsScalarsOfParameterConditionsStatement
import Definitions.hex_c6.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralFormsLogSupNormLowerBoundAbsoluteStatement
import Definitions.hex_10.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaNetDimensionAndPointCountBound
import Definitions.hex_38.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageBoundPolynomialDomination
import Definitions.hex_dc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPrimeDataCurveLiftingHeightBoundsStatement
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RecursivePageLatticeBoundStatement
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesIndefiniteLiftIndexStatement
import Definitions.hex_a9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesDefiniteLiftIndexStatement
import Definitions.hex_27.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIndexBoundHypothesesWithNetAllValuedPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.InputsAtRecord
namespace GlobalTheory.InputsAtRecord
theorem _root_.solution {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData (recPJ h j hj) ka wL wF) (S : Scal (recB h.toLawsCore)) (c : ℝ) (hG : GenOK h j hj large₂ G S c)
    (del th' rz alz th0 zc rq th iet et) :
    GenOK h j hj large₂ (FamilyHypotheses.refill G del th' rz alz th0 zc rq th iet et) S c := hG
end GlobalTheory.InputsAtRecord
