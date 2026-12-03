-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_nbhd_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:45:48.15793+00:00
-- url     : https://prove2.me/submissions/374dab98-fbb5-4310-b04b-21e9286e013b

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {y : T.RobbaExt ρ0} {c : ℝ}
    (hc : c < T.extNorm ρ0 (T.ptRadIoc hξ hr.le) y) :
    ∃ η > 0, T.ptRad ξ + η ≤ ρ0 ∧ ∀ σ : Set.Ioc (0 : ℝ) ρ0, T.ptRad ξ ≤ σ →
      (σ : ℝ) ≤ T.ptRad ξ + η → c < T.extNorm ρ0 σ y := by
  have hr0 := T.ptRad_pos' hξ
  set a : Set.Ioc (0 : ℝ) ρ0 := T.ptRadIoc hξ hr.le
  set b : Set.Ioc (0 : ℝ) ρ0 := ⟨(T.ptRad ξ + ρ0) / 2, by linarith, by linarith⟩
  have hab : (a : ℝ) ≤ b := by show T.ptRad ξ ≤ (T.ptRad ξ + ρ0) / 2; linarith
  have hcont := T.continuousOn_normR y a b
  have hmem : (a : ℝ) ∈ Set.Icc (a : ℝ) b := ⟨le_rfl, hab⟩
  have hca : c < T.normR y a := by rw [T.normR_eq]; exact hc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hcont a hmem) (T.normR y a - c)
    (by linarith)
  refine ⟨min (δ / 2) ((ρ0 - T.ptRad ξ) / 2), lt_min (by linarith) (by linarith),
    by linarith [min_le_right (δ / 2) ((ρ0 - T.ptRad ξ) / 2)], fun σ h1 h2 => ?_⟩
  have hσ : (σ : ℝ) ∈ Set.Icc (a : ℝ) b :=
    ⟨h1, by show (σ : ℝ) ≤ (T.ptRad ξ + ρ0) / 2; linarith [min_le_right (δ / 2) ((ρ0 - T.ptRad ξ) / 2)]⟩
  have hd : dist (σ : ℝ) a < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by show (0:ℝ) ≤ σ - T.ptRad ξ; linarith)]
    show (σ : ℝ) - T.ptRad ξ < δ
    linarith [min_le_left (δ / 2) ((ρ0 - T.ptRad ξ) / 2)]
  have := hδ' hσ hd
  rw [Real.dist_eq, T.normR_eq y σ] at this
  have := neg_abs_le (T.extNorm ρ0 σ y - T.normR y a)
  linarith
end GroundTheory.PAdicHodge.TeichLift
