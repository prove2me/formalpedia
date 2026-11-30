-- Prove2me | Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:10.995812+00:00
-- url     : https://prove2.me/theorems/29130bee-6e1d-52a0-b5bf-f20ac0f8c659
-- title:
--   Has Deriv At Phi Col
-- statement:
--   Definitions and structural lemmas for Has Deriv At Phi Col, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasDerivAtPhiCol.lean

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_a8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtDetOfOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace GlobalTheory.HolDS.DerPt
section Gen
variable {n : Type} [Fintype n] [DecidableEq n]
end Gen
variable {p q : ℕ}
end GlobalTheory.HolDS.DerPt


