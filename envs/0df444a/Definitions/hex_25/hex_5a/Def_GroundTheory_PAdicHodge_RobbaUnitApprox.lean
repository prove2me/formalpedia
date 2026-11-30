-- Prove2me | Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
-- name    : GroundTheory_PAdicHodge_RobbaUnitApprox
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:28:50.195463+00:00
-- url     : https://prove2.me/theorems/255a00ac-afe2-4499-8151-2350c1683c30
-- title:
--   Robba Unit Approx
-- statement:
--   Definitions and structural lemmas for Robba Unit Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace Laurent
variable {a : ℤ → K} {ρ : ℝ}
end Laurent
namespace AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]
end AnnulusRing
namespace Laurent
def tNeg (t : ℤ → K) : ℤ → K := trunc t (Set.Iio 0)
def tSmall (t : ℤ → K) : ℤ → K := trunc t {n | 0 ≤ n ∧ ‖t n‖ ≤ 1}
def tBig (t : ℤ → K) : ℤ → K := trunc t {n | 0 ≤ n ∧ 1 < ‖t n‖}
section Step
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}
end Step
end Laurent
namespace Laurent
section Iteration
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}
end Iteration
end Laurent
end GroundTheory.PAdicHodge


