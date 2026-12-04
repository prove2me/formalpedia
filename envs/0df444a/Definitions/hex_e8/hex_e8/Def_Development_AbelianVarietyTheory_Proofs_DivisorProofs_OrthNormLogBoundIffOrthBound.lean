-- Prove2me | Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:15:58.217272+00:00
-- url     : https://prove2.me/theorems/e8e863fb-2b01-5900-881f-fb6e284a88cb
-- title:
--   Orth Norm Log Bound Iff Orth Bound
-- statement:
--   Definitions and structural lemmas for Orth Norm Log Bound Iff Orth Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthNormLogBoundIffOrthBound.lean

import Mathlib
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledCoisometryNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.BrNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke
section
variable {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι] {N n : ℕ}
end
end GlobalTheory.BrNormCompare


