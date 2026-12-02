-- Prove2me | solution 1 for DeGiorgi.tendsto_zero_of_le_pair_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:07.022819+00:00
-- url     : https://prove2.me/submissions/89653f9d-0bde-4e3e-bc4d-ab858bcb2091

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add

section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem tendsto_pair_sum_atTop_zero
    {a : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (nhds 0)) :
    Tendsto (fun nm : ℕ × ℕ => a nm.1 + a nm.2) atTop (nhds 0) := by
  rw [← Filter.prod_atTop_atTop_eq]
  simpa using (ha.comp Filter.tendsto_fst).add (ha.comp Filter.tendsto_snd)
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {b : ℕ × ℕ → ℝ≥0∞} {a : ℕ → ℝ≥0∞}
    (hb : ∀ nm : ℕ × ℕ, b nm ≤ a nm.1 + a nm.2)
    (ha : Tendsto a atTop (nhds 0)) :
    Tendsto b atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pair_sum_atTop_zero ha) (fun _ => bot_le) hb
end DeGiorgi
