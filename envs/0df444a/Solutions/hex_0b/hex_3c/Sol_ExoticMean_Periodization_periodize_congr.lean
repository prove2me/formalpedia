-- Prove2me | solution 1 for ExoticMean.Periodization.periodize_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:57.03604+00:00
-- url     : https://prove2.me/submissions/6bf9d32a-920c-4ebd-a482-3a134c239df1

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
theorem _root_.solution (f g : TestFunction) (heq : f.val =ᵐ[volume] g.val) :
    periodize f = periodize g := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [f.periodize_ae, g.periodize_ae, ae_shifts heq] with r hf hg hr
  rw [hf, hg]
  exact tsum_congr hr
end ExoticMean.Periodization
