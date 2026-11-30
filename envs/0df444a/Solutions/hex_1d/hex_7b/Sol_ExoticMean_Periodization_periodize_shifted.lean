-- Prove2me | solution 1 for ExoticMean.Periodization.periodize_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:01.875906+00:00
-- url     : https://prove2.me/submissions/52bc1f52-14b8-44ba-8e1b-56db6ecd1eb8

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_6a.hex_59.Thm_ExoticMean_Periodization_TestFunction_periodize_ae

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (a : ℝ) (f : TestFunction) :
    periodize (shifted a f) = translate a (periodize f) := by
  apply Subtype.ext
  apply Lp.ext
  have hs := (measurePreserving_add_left (volume : Measure ℝ) (-a)).quasiMeasurePreserving.ae
      f.periodize_ae
  filter_upwards [(shifted a f).periodize_ae, shift_ae a (periodize f).val, hs]
    with r hf hg hh
  change (periodize (shifted a f)).val r = (shift a (periodize f).val) r
  rw [hf, hg, hh]
  unfold raw
  apply tsum_congr
  intro k
  change f.val (-a + (r + k)) = f.val ((-a + r) + k)
  rw [add_assoc]
end ExoticMean.Periodization
