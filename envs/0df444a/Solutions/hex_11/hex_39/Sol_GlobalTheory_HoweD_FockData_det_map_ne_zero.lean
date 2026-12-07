-- Prove2me | solution 1 for GlobalTheory.HoweD.FockData.det_map_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:58:35.654892+00:00
-- url     : https://prove2.me/submissions/2cbe3452-15ce-4e5f-8b2c-df62b79bdeeb

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_84.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockMapSignaturesDependOnPlaceStatement
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSignatureOrthonormalFrameEigenOfCartanInvoStatement
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstMemberLieActionFockPlusTraceStatement
import Definitions.hex_5e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweSplittingActsFockActionPlusTraceMultiplesStatement
import Definitions.hex_05.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceEqRangeFockMapVariableSignatuStatement
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramesFockMapPolynomialLieActions
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
open GlobalTheory GlobalTheory.HoweD GlobalTheory.HoweD.FockData
namespace GlobalTheory.HoweD.FockData
theorem _root_.solution {E : Type} [Field E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (τ : E →+* ℂ) (h : J.det ≠ 0) :
    (J.map τ).det ≠ 0 := by
  rw [show J.map τ = τ.mapMatrix J from rfl, ← RingHom.map_det]
  exact (map_ne_zero τ).2 h
end GlobalTheory.HoweD.FockData
