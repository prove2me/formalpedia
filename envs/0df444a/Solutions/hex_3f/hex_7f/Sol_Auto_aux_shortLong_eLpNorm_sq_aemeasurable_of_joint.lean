-- Prove2me | solution 1 for Auto.aux_shortLong_eLpNorm_sq_aemeasurable_of_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:24:58.52893+00:00
-- url     : https://prove2.me/submissions/6e915e3e-0a5b-4cce-a069-e810e36cf9b4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hjoint : AEStronglyMeasurable (fun tx : ℝ × EuclideanSpace ℝ (Fin n) ↦
      g tx.1 tx.2) (volume.prod volume)) :
    AEMeasurable (fun t ↦ eLpNorm (g t) 2 volume ^ (2 : ℝ)) volume := by
  have hinner : AEMeasurable (fun t ↦ ∫⁻ x,
      ‖g t x‖ₑ ^ (2 : ℝ)) volume := by
    exact (hjoint.enorm.pow_const _).lintegral_prod_right
  refine hinner.congr ?_
  filter_upwards [] with t
  symm
  simpa [ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := g t)
      (p := (2 : NNReal)) (by norm_num))
end Auto
