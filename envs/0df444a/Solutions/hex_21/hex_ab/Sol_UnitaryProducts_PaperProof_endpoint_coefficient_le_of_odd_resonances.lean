-- Prove2me | solution 1 for UnitaryProducts.PaperProof.endpoint_coefficient_le_of_odd_resonances
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:23:47.227392+00:00
-- url     : https://prove2.me/submissions/367a1bd9-c6bd-4f5e-bd39-9739d93d00fd

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Theorems.hex_1c.hex_17.Thm_UnitaryProducts_PaperProof_coefficient_le_of_odd_resonances

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w c : ℝ}
    (hw : 0 < w) (hw2 : w < 2 * π)
    (hbound : ∀ (ω : ℝ) (T m : ℕ), 0 < ω → ω < w → 0 < T →
      (T : ℝ) * ω = (2 * m + 1) * π →
      1 / (2 * ω * Real.sin (ω / 2)) - 1 / ω ^ 2 ≤ c) :
    1 / (2 * w * Real.sin (w / 2)) - 1 / w ^ 2 ≤ c := by
  have hsin : 0 < Real.sin (w / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hden : ContinuousAt (fun x : ℝ ↦ 2 * x * Real.sin (x / 2)) w := by fun_prop
  have hf : ContinuousAt (fun x : ℝ ↦ 1 / (2 * x * Real.sin (x / 2)) - 1 / x ^ 2) w :=
    (continuousAt_const.div hden (by positivity)).sub
      (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hw.ne'))
  exact coefficient_le_of_odd_resonances
    (f := fun x : ℝ ↦ 1 / (2 * x * Real.sin (x / 2)) - 1 / x ^ 2) (w := w) (c := c) hw hf hbound
end UnitaryProducts.PaperProof
