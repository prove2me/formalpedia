-- Prove2me | Definitions.hex_87.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessian
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:45.133356+00:00
-- url     : https://prove2.me/theorems/87b808ef-8038-4550-977b-268b18fbc5da
-- title:
--   Flat Chern Log Hessian
-- statement:
--   Definitions and structural lemmas for Flat Chern Log Hessian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatChernLogHessian.lean

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_da.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureFormVerticalRiemannStatement
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogVerticalStatement
import Definitions.hex_d4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialMixedDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.FlatHessian
end GlobalTheory.FlatHessian


