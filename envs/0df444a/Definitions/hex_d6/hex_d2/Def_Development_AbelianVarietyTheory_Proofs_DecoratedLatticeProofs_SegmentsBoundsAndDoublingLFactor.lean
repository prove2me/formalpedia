-- Prove2me | Definitions.hex_d6.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SegmentsBoundsAndDoublingLFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SegmentsBoundsAndDoublingLFactor
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:14:38.265099+00:00
-- url     : https://prove2.me/theorems/d6d2c2b3-d76e-5a82-9ac8-3d37e160d024
-- title:
--   Segments Bounds And Doubling LFactor
-- statement:
--   Definitions and structural lemmas for Segments Bounds And Doubling LFactor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SegmentsBoundsAndDoublingLFactor.lean

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.LFun.SegFactor
open GlobalTheory.LFun
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.LFun.SegFactor


