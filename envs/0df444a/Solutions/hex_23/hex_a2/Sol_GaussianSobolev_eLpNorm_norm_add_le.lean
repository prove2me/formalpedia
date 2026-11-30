-- Prove2me | solution 1 for GaussianSobolev.eLpNorm_norm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:08.0386+00:00
-- url     : https://prove2.me/submissions/2bb2cc1e-e3d8-4683-9372-f0d21b51daf9

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 2000000
namespace GaussianSobolev
theorem _root_.solution {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => ‖f x‖ + ‖g x‖) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
  -- Pre-compute norm measurability to avoid repeated elaboration
  have hfn : AEStronglyMeasurable (fun x => ‖f x‖) μ := hf.norm
  have hgn : AEStronglyMeasurable (fun x => ‖g x‖) μ := hg.norm
  have h1 : (fun x => ‖f x‖ + ‖g x‖) = (fun x => ‖f x‖) + (fun x => ‖g x‖) := rfl
  rw [h1]
  have hadd := eLpNorm_add_le hfn hgn (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp only [eLpNorm_norm] at hadd
  exact hadd
end GaussianSobolev
