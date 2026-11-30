-- Prove2me | solution 1 for Auto.aux_reduction_diagonal_convolution_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:53:02.804307+00:00
-- url     : https://prove2.me/submissions/9b4a0716-74f0-4109-a60e-42e44d982e59

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_6d.hex_82.Thm_Auto_aux_eLpNorm_one_integral_slice_le
public import Theorems.hex_b1.hex_83.Thm_Auto_aux_eLpNorm_one_le_of_integral_norm_le
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (M : RealPlane → ℝ) (hM : MemW0 M) (rho : ℝ → ℝ) (hrho : MemW0 rho) :
    eLpNorm (fun v : RealPlane =>
      ∫ p : ℝ, M (v.1 - p, v.2 - p) * rho p) 1 volume ≤
      ENNReal.ofReal ((∫ v : RealPlane, ‖M v‖) * ∫ p : ℝ, ‖rho p‖) := by
  let K : RealPlane × ℝ → ℝ := fun vp =>
    M (vp.1.1 - vp.2, vp.1.2 - vp.2) * rho vp.2
  have hKmeas : AEStronglyMeasurable K
      ((volume : Measure RealPlane).prod (volume : Measure ℝ)) := by
    apply Continuous.aestronglyMeasurable
    dsimp [K]
    exact (hM.1.comp ((continuous_fst.fst.sub continuous_snd).prodMk
      (continuous_fst.snd.sub continuous_snd))).mul
      (hrho.1.comp continuous_snd)
  have hMint : Integrable M := aux_memW0_integrable_of_addHaar hM
  have hrhoint : Integrable rho := aux_memW0_integrable_of_addHaar hrho
  have hK : Integrable K ((volume : Measure RealPlane).prod (volume : Measure ℝ)) := by
    rw [integrable_prod_iff' hKmeas]
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · dsimp [K]
      convert (hMint.comp_sub_right (p, p)).mul_const (rho p) using 1
      funext x
      rcases x with ⟨x₀, x₁⟩
      simp [sub_eq_add_neg]
    · have hnorm (p : ℝ) :
          (∫ v : RealPlane, ‖K (v, p)‖) =
            (∫ v : RealPlane, ‖M v‖) * ‖rho p‖ := by
        simp only [K, norm_mul]
        rw [integral_mul_const]
        congr 1
        exact integral_sub_right_eq_self (fun v : RealPlane => ‖M v‖) (p, p)
      convert hrhoint.norm.const_mul (∫ v : RealPlane, ‖M v‖) using 1
      ext p
      rw [hnorm]
  have hKnorm :
      (∫ vp : RealPlane × ℝ, ‖K vp‖ ∂((volume : Measure RealPlane).prod volume)) =
        (∫ v : RealPlane, ‖M v‖) * ∫ p : ℝ, ‖rho p‖ := by
    calc
      (∫ vp : RealPlane × ℝ, ‖K vp‖ ∂((volume : Measure RealPlane).prod volume)) =
          ∫ v : RealPlane, ∫ p : ℝ, ‖K (v, p)‖ :=
        integral_prod _ hK.norm
      _ = ∫ p : ℝ, ∫ v : RealPlane, ‖K (v, p)‖ :=
        integral_integral_swap hK.norm
      _ = ∫ p : ℝ, (∫ v : RealPlane, ‖M v‖) * ‖rho p‖ := by
        congr with p
        simp only [K, norm_mul]
        rw [integral_mul_const]
        congr 1
        exact integral_sub_right_eq_self (fun v : RealPlane => ‖M v‖) (p, p)
      _ = (∫ v : RealPlane, ‖M v‖) * ∫ p : ℝ, ‖rho p‖ := by
        rw [integral_const_mul]
  have hslice := aux_eLpNorm_one_integral_slice_le
    (volume : Measure RealPlane) (volume : Measure ℝ) hK.aestronglyMeasurable
  calc
    eLpNorm (fun v : RealPlane => ∫ p : ℝ, M (v.1 - p, v.2 - p) * rho p) 1 volume =
        eLpNorm (fun v : RealPlane => ∫ p : ℝ, K (v, p)) 1 volume := by rfl
    _ ≤ eLpNorm K 1 ((volume : Measure RealPlane).prod volume) := hslice
    _ ≤ ENNReal.ofReal ((∫ vp : RealPlane × ℝ, ‖K vp‖
          ∂((volume : Measure RealPlane).prod volume))) :=
      aux_eLpNorm_one_le_of_integral_norm_le hK le_rfl
    _ = ENNReal.ofReal ((∫ v : RealPlane, ‖M v‖) * ∫ p : ℝ, ‖rho p‖) := by
      rw [hKnorm]
end Auto
