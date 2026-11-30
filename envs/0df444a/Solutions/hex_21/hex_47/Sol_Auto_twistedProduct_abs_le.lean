-- Prove2me | solution 1 for Auto.twistedProduct_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:19.491148+00:00
-- url     : https://prove2.me/submissions/bf679381-2550-4b6c-b20b-94e4a56a2dcf

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    |∏ i, f i (x + s • WithLp.toLp 2 (Pi.single i (1 : ℝ)) )| ≤
      ∏ i, SchwartzMap.seminorm ℝ 0 0 (f i) := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod
  · intro i hi
    positivity
  · intro i hi
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ (f i)
      (x + s • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
end Auto
