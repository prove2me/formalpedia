-- Prove2me | solution 1 for Auto.aux_planeFourier_sub_of_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:57:31.107694+00:00
-- url     : https://prove2.me/submissions/cbb9bf74-4a88-42f3-aee6-09979e7a7513

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_ab.hex_4d.Thm_Auto_aux_fourier_sub_euclidean_vanishing
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (M N : RealPlane → ℝ)
    (hM : MemW0 M) (hN : MemW0 N) (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (fun v => M v - N v) xi =
      aux_planeFourier M xi - aux_planeFourier N xi := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun z => (M (z 0, z 1) : ℂ)
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun z => (N (z 0, z 1) : ℂ)
  have hf : Integrable f := by
    exact aux_memW0_integrable_of_addHaar
      (show MemW0 f by simpa [f] using
        aux_memW0_complex_ofReal_vanishing _ (aux_plane_memW0 M hM))
  have hg : Integrable g := by
    exact aux_memW0_integrable_of_addHaar
      (show MemW0 g by simpa [g] using
        aux_memW0_complex_ofReal_vanishing _ (aux_plane_memW0 N hN))
  simpa [aux_planeFourier, f, g] using
    aux_fourier_sub_euclidean_vanishing f g hf hg xi
end Auto
