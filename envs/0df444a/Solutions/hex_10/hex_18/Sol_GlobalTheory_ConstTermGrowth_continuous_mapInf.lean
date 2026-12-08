-- Prove2me | solution 1 for GlobalTheory.ConstTermGrowth.continuous_mapInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:40:53.00729+00:00
-- url     : https://prove2.me/submissions/c27c6904-02c2-48e1-9c43-c03fe7c3cb70

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_25.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasing
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Theorems.hex_7b.hex_32.Thm_GlobalTheory_ConstTermGrowth_continuous_pInf_alt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.AutGrowth
open GlobalTheory GlobalTheory.ConstTermGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.ConstTermGrowth
theorem _root_.solution : Continuous (Matrix.GeneralLinearGroup.map (n := Fin a) (pInf E)) :=
  Continuous.units_map _ (continuous_id.matrix_map continuous_pInf_alt)
end GlobalTheory.ConstTermGrowth
