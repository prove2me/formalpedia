-- Prove2me | solution 1 for Auto.aux_sk_gammaGaussian_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:16.981144+00:00
-- url     : https://prove2.me/submissions/da58cc71-afb3-4415-bd17-b3fc52577f78

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_82.hex_dc.Thm_Auto_aux_twoDimensionalGaussian_nonneg
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (a : Fin γ.k) (j : ℤ) (v : RealPlane) : 0 ≤ gammaGaussian γ a j v := by
  unfold gammaGaussian
  apply aux_twoDimensionalGaussian_nonneg
  intro r
  exact aux_spacedSequence_pos (γ.scales_spaced a r) j
end Auto
