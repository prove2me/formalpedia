-- Prove2me | Definitions.hex_fe.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitian
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:28:51.26825+00:00
-- url     : https://prove2.me/theorems/fedc031a-f0ea-4b1a-a34a-4e350c5ff4c4
-- title:
--   Ddbar Form Interpolated Hermitian
-- statement:
--   Definitions and structural lemmas for Ddbar Form Interpolated Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitian.lean

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.InterpCurv
section Frame
variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
end Frame
end GlobalTheory.InterpCurv


