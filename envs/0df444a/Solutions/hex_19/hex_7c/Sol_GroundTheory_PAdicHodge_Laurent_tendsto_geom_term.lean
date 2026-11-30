-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.tendsto_geom_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:34.738736+00:00
-- url     : https://prove2.me/submissions/1684b4bd-e591-435e-8507-69f0a4d2c929

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Theorems.hex_9a.hex_45.Thm_GroundTheory_PAdicHodge_Laurent_norm_geom_term_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg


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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b u : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hρ : 0 < ρ) (hu : ConvergesAt u ρ) (hq : gaussNorm u ρ < 1) (n : ℤ) :
    Tendsto (fun k : ℕ => (-1) ^ k * cpow u k n) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (gaussNorm_nonneg hρ) hq).div_const (ρ ^ n)
  rw [zero_div] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => norm_geom_term_le hρ hu k n) h
end GroundTheory.PAdicHodge.Laurent
