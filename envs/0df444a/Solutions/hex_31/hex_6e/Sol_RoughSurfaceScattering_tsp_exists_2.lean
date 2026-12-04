-- Prove2me | solution 2 for RoughSurfaceScattering.tsp_exists
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:26:58.069678+00:00
-- url     : https://prove2.me/submissions/04eb645c-dcb2-4213-b774-80afaf394eb4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_ba.hex_59.Thm_RoughSurfaceScattering_mop_solvable
import Theorems.hex_ab.hex_96.Thm_RoughSurfaceScattering_layer_ansatz_tsp_limits

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ) (hpar : ParamCond kp km μ)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (g1 g2 : ℝ → ℂ)
    (hg1 : IsBC1AlphaGam f α g1) (hg2 : IsBC0AlphaGam f α g2) :
    ∃ u : (R2 → ℂ) × (R2 → ℂ), IsTSPSolution f kp km μ g1 g2 u.1 u.2 := by
  obtain ⟨φ, ψ, hφ, hψ, hM⟩ := mop_solvable f hf kp km μ hpar α hα0 hα1 (finf f - 1) (fsup f + 1)
    (by linarith) (by linarith) g1 g2 hg1 hg2
  exact ⟨(_, _), layer_ansatz_tsp_limits f hf kp km μ hpar α hα0 hα1 (finf f - 1) (fsup f + 1)
    (by linarith) (by linarith) g1 g2 φ ψ hφ hψ hM⟩
