-- Prove2me | Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:57:28.963269+00:00
-- url     : https://prove2.me/theorems/5d251a05-d9e9-5a94-b070-66f8fae0a775
-- title:
--   Cap Commute Rt Inf GL
-- statement:
--   Definitions and structural lemmas for Cap Commute Rt Inf GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CapCommuteRtInfGL.lean

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_bf.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QminorSwapAdjacent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Formalism.REAL
namespace GlobalTheory.CapAdInv
section Algebra
variable {A : Type} [Ring A] [Algebra ℂ A]
end Algebra
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CapAdInv


