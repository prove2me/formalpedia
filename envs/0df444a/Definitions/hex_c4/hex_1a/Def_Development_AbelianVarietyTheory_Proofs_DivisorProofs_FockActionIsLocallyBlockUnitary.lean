-- Prove2me | Definitions.hex_c4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionIsLocallyBlockUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionIsLocallyBlockUnitary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:40:30.238501+00:00
-- url     : https://prove2.me/theorems/c41a6883-a464-5136-8f0e-685c298061d0
-- title:
--   Fock Action Is Locally Block Unitary
-- statement:
--   Definitions and structural lemmas for Fock Action Is Locally Block Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionIsLocallyBlockUnitary.lean

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_b9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR MvPolynomial
namespace GlobalTheory.HoweR
end GlobalTheory.HoweR


