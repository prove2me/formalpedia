-- Prove2me | Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:26.001088+00:00
-- url     : https://prove2.me/theorems/5c46ea87-c5d9-5b84-8536-9c27e9d6fd5f
-- title:
--   Avg Eq Of Le Right Stabiliser
-- statement:
--   Definitions and structural lemmas for Avg Eq Of Le Right Stabiliser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AvgEqOfLeRightStabiliser.lean

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
namespace GlobalTheory.BCT
end GlobalTheory.BCT


