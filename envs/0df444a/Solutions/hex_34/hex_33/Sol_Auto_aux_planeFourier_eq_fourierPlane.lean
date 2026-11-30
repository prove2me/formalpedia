-- Prove2me | solution 1 for Auto.aux_planeFourier_eq_fourierPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:14:54.837846+00:00
-- url     : https://prove2.me/submissions/80c3bc36-4555-4705-bdbc-3dd1c3fb6880

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (M : RealPlane → ℝ) (xi eta : ℝ) :
    aux_planeFourier M (WithLp.toLp 2 ![xi, eta]) =
      aux_fourierPlane M (xi, eta) := by
  rw [aux_planeFourier, Real.fourier_eq']
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ RealPlane :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm.trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  let H : RealPlane → ℂ := fun v =>
    (M v : ℂ) * Complex.exp
      (-((2 : ℂ) * Real.pi * Complex.I * (v.1 * xi + v.2 * eta)))
  have hpoint : (fun u : EuclideanSpace ℝ (Fin 2) =>
      Complex.exp (↑(-2 * Real.pi * ⟪u, WithLp.toLp 2 ![xi, eta]⟫) * Complex.I) •
        (M (u 0, u 1) : ℂ)) = H ∘ e := by
    funext u
    dsimp [H, e, Function.comp_def]
    change Complex.exp (↑(-2 * Real.pi * ⟪u, WithLp.toLp 2 ![xi, eta]⟫) * Complex.I) *
        (M (u 0, u 1) : ℂ) = _
    rw [PiLp.inner_apply]
    simp [MeasurableEquiv.finTwoArrow_apply, Fin.sum_univ_two]
    ring_nf
  rw [hpoint]
  exact he.integral_comp' H
end Auto
