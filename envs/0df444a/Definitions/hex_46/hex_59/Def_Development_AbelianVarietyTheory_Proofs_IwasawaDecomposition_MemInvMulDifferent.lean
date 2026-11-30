-- Prove2me | Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:56:28.740292+00:00
-- url     : https://prove2.me/theorems/46595a50-37ba-5228-b596-8984e0372a16
-- title:
--   Mem Inv Mul Different
-- statement:
--   Definitions and structural lemmas for Mem Inv Mul Different, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemInvMulDifferent.lean

import Mathlib
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField GlobalTheory.Mem.Per
open scoped Pointwise nonZeroDivisors
namespace GlobalTheory.Mem.EigenLine
variable {R : Ranks} (H : Host R)
end GlobalTheory.Mem.EigenLine


