-- Prove2me | Definitions.hex_12.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:47:26.803462+00:00
-- url     : https://prove2.me/theorems/12000fa1-f56c-4e3d-b8d7-1495d3b88dd6
-- title:
--   Cutoff Deriv Bound
-- statement:
--   Definitions and structural lemmas for Cutoff Deriv Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffDerivBound.lean

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff


