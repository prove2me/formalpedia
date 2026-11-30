-- Prove2me | Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:47:25.753947+00:00
-- url     : https://prove2.me/theorems/f1d45366-752f-46a3-863a-190969ed8d60
-- title:
--   Holomorphic Vanishing Divisible Coord
-- statement:
--   Definitions and structural lemmas for Holomorphic Vanishing Divisible Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology Interval
open Filter Metric Set
namespace GlobalTheory.CoordDivision
noncomputable def seg {e : ℕ} (k : Fin e) (t : ℝ) (z : Fin e → ℂ) : Fin e → ℂ :=
  z + (((t : ℂ) - 1) * z k) • Pi.single k 1
end GlobalTheory.CoordDivision


