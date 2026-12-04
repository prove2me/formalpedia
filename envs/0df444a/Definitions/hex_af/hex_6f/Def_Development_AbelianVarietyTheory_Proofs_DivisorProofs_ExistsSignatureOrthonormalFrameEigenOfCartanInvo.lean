-- Prove2me | Definitions.hex_af.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSignatureOrthonormalFrameEigenOfCartanInvo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSignatureOrthonormalFrameEigenOfCartanInvo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:39:53.91272+00:00
-- url     : https://prove2.me/theorems/af6fd6c0-b2d2-5620-9bf7-eb5167e9892e
-- title:
--   Exists Signature Orthonormal Frame Eigen Of Cartan Invo
-- statement:
--   Definitions and structural lemmas for Exists Signature Orthonormal Frame Eigen Of Cartan Invo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSignatureOrthonormalFrameEigenOfCartanInvo.lean

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
noncomputable section
namespace GlobalTheory.HoweD.FrameCartan
open Matrix GlobalTheory.RealLift.HermitianFrameExistence
open scoped ComplexOrder
end GlobalTheory.HoweD.FrameCartan
end


