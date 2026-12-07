-- Prove2me | Definitions.hex_fc.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineActionDerivativePureTensor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineActionDerivativePureTensor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:39.382488+00:00
-- url     : https://prove2.me/theorems/fc882998-184d-5523-92b4-8618d3516d20
-- title:
--   Line Action Derivative Pure Tensor
-- statement:
--   Definitions and structural lemmas for Line Action Derivative Pure Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineActionDerivativePureTensor.lean

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_15.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open Filter Topology
open scoped Classical
namespace GlobalTheory.ThKKernelLine
end GlobalTheory.ThKKernelLine


