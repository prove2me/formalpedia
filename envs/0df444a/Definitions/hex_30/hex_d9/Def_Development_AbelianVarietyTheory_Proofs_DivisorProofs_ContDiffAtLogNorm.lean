-- Prove2me | Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:32:54.696267+00:00
-- url     : https://prove2.me/theorems/30d92044-9f05-57e8-b4d7-09f73474d0c1
-- title:
--   Cont Diff At Log Norm
-- statement:
--   Definitions and structural lemmas for Cont Diff At Log Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtLogNorm.lean

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.Mean4O
namespace BdSec
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ}
variable {r : X → ℝ}
end BdSec
end GlobalTheory.Mean4O


