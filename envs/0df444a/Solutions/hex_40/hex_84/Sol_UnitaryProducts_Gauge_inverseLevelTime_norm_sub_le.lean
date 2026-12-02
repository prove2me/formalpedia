-- Prove2me | solution 1 for UnitaryProducts.Gauge.inverseLevelTime_norm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:14:42.651333+00:00
-- url     : https://prove2.me/submissions/e7f0d4c0-aee9-498d-a2f9-7f736356ab72

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Theorems.hex_9a.hex_72.Thm_UnitaryProducts_inverseLevelTime_mem
public import Theorems.hex_93.hex_50.Thm_UnitaryProducts_inverseLevelTime_osc

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
namespace Gauge
theorem _root_.solution {H : ℝ → 𝕄} {φ : ℝ → ℝ} {T : ℝ}
    (hg : Gauge H φ 0 T) (hT : 0 ≤ T) {n j : ℕ} (hj : j < n)
    {x y : ℝ} (hx : x ∈ Ioo (inverseLevelTime φ T n j) (inverseLevelTime φ T n (j + 1)))
    (hy : y ∈ Ioo (inverseLevelTime φ T n j) (inverseLevelTime φ T n (j + 1))) :
    ‖H x - H y‖ ≤ (φ T - φ 0) / n := by
  have hℓ : 0 ≤ φ T - φ 0 := sub_nonneg.mpr (hg.mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
  have hxI : x ∈ Icc 0 T := ⟨(inverseLevelTime_mem hT hℓ j).1.trans hx.1.le,
    hx.2.le.trans (inverseLevelTime_mem hT hℓ (j + 1)).2⟩
  have hyI : y ∈ Icc 0 T := ⟨(inverseLevelTime_mem hT hℓ j).1.trans hy.1.le,
    hy.2.le.trans (inverseLevelTime_mem hT hℓ (j + 1)).2⟩
  rcases le_total y x with hyx | hxy
  · exact (hg.dominates y hyI x hxI hyx).trans (inverseLevelTime_osc hT hg.mono hj hy.1 hyx hx.2)
  · rw [norm_sub_rev]
    exact (hg.dominates x hxI y hyI hxy).trans (inverseLevelTime_osc hT hg.mono hj hx.1 hxy hy.2)
end Gauge
end UnitaryProducts
