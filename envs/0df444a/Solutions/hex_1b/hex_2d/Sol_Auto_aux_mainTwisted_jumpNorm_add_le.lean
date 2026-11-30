-- Prove2me | solution 1 for Auto.aux_mainTwisted_jumpNorm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:55:09.513296+00:00
-- url     : https://prove2.me/submissions/88716623-3e20-486b-948c-62e29e1a7b73

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_76.hex_f0.Thm_Auto_aux_mainTwisted_jump_norm_add_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution {n J : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (t : aux_scaleChain J) (j : Fin J) (u v : ℝ → ℝ)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    aux_mainTwisted_jumpNorm f t j (u + v) ≤
      aux_mainTwisted_jumpNorm f t j u + aux_mainTwisted_jumpNorm f t j v := by
  simpa only [aux_mainTwisted_jumpNorm] using
    aux_mainTwisted_jump_norm_add_le hn f t j u v hu hv
end Auto
