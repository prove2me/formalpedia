-- Prove2me | solution 1 for Auto.aux_twistedAverage_add_of_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:24.922143+00:00
-- url     : https://prove2.me/submissions/47c0976e-da3a-431b-b470-a0e412d0d27e

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_13.hex_e4.Thm_Auto_aux_normASum_kernel_memW0
public import Theorems.hex_d4.hex_2f.Thm_Auto_aux_normASum_twistedAverage_add_of_memLp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (u v : ℝ → ℝ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    twistedAverage (u + v) (fun i x ↦ f i x) =
      twistedAverage u (fun i x ↦ f i x) + twistedAverage v (fun i x ↦ f i x) := by
  let K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ := fun uv =>
    ∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have hK : MemW0 K := by
    simpa [K] using aux_normASum_kernel_memW0 hn f
  exact aux_normASum_twistedAverage_add_of_memLp f K hK u v hu hv
    (by intro x s; simp [K])
end Auto
