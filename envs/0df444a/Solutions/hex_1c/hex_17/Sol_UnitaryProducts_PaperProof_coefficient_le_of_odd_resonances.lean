-- Prove2me | solution 1 for UnitaryProducts.PaperProof.coefficient_le_of_odd_resonances
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:22:47.830633+00:00
-- url     : https://prove2.me/submissions/9fbb7639-7aa3-4e65-ac84-4541db3cb943

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Theorems.hex_c3.hex_ff.Thm_UnitaryProducts_PaperProof_exists_odd_resonant_width

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {f : ℝ → ℝ} {w c : ℝ}
    (hw : 0 < w) (hf : ContinuousAt f w)
    (hbound : ∀ (ω : ℝ) (T m : ℕ), 0 < ω → ω < w → 0 < T →
      (T : ℝ) * ω = (2 * m + 1) * π → f ω ≤ c) : f w ≤ c := by
  by_contra hnot
  have hcw : c < f w := lt_of_not_ge hnot
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf (f w - c) (sub_pos.mpr hcw)
  let a := max (w / 2) (w - δ / 2)
  have ha : 0 < a := lt_of_lt_of_le (by positivity : (0 : ℝ) < w / 2) (le_max_left _ _)
  have haw : a < w := max_lt_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨ω, T, m, haω, hωw, hT, hodd⟩ := exists_odd_resonant_width ha haw
  have hω : 0 < ω := ha.trans haω
  have hdist : dist ω w < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hωw)]
    have hlow : w - δ / 2 < ω := (le_max_right _ _).trans_lt haω
    linarith
  have hsmall := hclose hdist
  rw [Real.dist_eq] at hsmall
  have hlo := (abs_lt.mp hsmall).1
  have hb := hbound ω T m hω hωw hT hodd
  linarith
end UnitaryProducts.PaperProof
