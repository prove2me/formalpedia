-- Prove2me | solution 1 for Auto.aux_uniPairB_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:04:08.675517+00:00
-- url     : https://prove2.me/submissions/c88bb363-5617-42bf-8c75-162f64e32073

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_95.hex_ef.Thm_Auto_aux_uniPairBReal_smooth

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairB := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x => (aux_uniPairBReal x : ℂ))
  simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp aux_uniPairBReal_smooth
end Auto
