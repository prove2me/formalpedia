-- Prove2me | solution 1 for Auto.fintype_plane_product_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:14:33.42014+00:00
-- url     : https://prove2.me/submissions/6e3a814a-4515-456c-b2fe-00dfaade458b

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_eb.hex_7d.Thm_Auto_aux_fintype_plane_product_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (f : Fin d → RealPlane → ℝ) (hf : ∀ a, MemW0 (f a)) :
    MemW0 (fun y : RealVector d × RealVector d =>
      ∏ a, f a (y.1 a, y.2 a)) :=
  aux_fintype_plane_product_memW0 d f hf
end Auto
