-- Prove2me | solution 1 for GlobalTheory.LocalPure.symplO_wAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:23.487718+00:00
-- url     : https://prove2.me/submissions/07317d9b-453a-46e9-88f6-204859622ca3

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaLocalFactorsStableHeisenbergAwayStatement
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlacePropertiesStatement
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_c3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCompressionFinitePlaceLatticeVacuaScalStatement
import Definitions.hex_bf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCompressionRealPlaceFockVacuaScalarStatement
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixComponentAtPlaceMemCompletedLatticeStatement
import Definitions.hex_ec.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqSumWeilComponentsAddTwoSmulLatticeStatement
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPureTensorBaseVectorAndLocalFactor
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_PlaceModel_symplO_zero_right
import Theorems.hex_87.hex_71.Thm_GlobalTheory_PlaceTensor_wAt_eq_smul
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right
import Theorems.hex_10.hex_93.Thm_GlobalTheory_T_cmAdeleIdempotentOfPlace_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalPure
variable {D : D7}
namespace GlobalTheory.LocalPure
theorem _root_.solution (S T : HSp D) {p : Place D} (w : WO S T) {z : WO S T} (hz : wAt p z = 0) :
    symplO S T (wAt p w) z = 0 := by
  rw [wAt_eq_smul, GlobalTheory.SplitScalar.symplO_smul, (GlobalTheory.T.cmAdeleIdempotentOfPlace_properties D).2.2.1 p, ← wAt_eq_smul, hz,
    GlobalTheory.SplitScalar.symplO_zero_right]
end GlobalTheory.LocalPure
