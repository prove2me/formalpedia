-- Prove2me | solution 1 for Auto.aux_sqrt_sigmaScalePair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:31.661751+00:00
-- url     : https://prove2.me/submissions/f932a655-7605-463a-9742-1740364c5655

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (r : ℤ) :
    Real.sqrt ((aux_sigmaScalePair γ ι i 0 r) ^ 2 +
      (aux_sigmaScalePair γ ι i 1 r) ^ 2) = aux_sigmaScale γ ι i r := by
  have hpos : 0 < aux_sigmaScale γ ι i r := (aux_sigmaScale_spaced γ ι i r).1
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  rw [show aux_sigmaScalePair γ ι i 0 r = (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i r by rfl]
  rw [show aux_sigmaScalePair γ ι i 1 r = (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i r by rfl]
  have hsq : ((Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i r) ^ 2 +
      ((Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i r) ^ 2 = (aux_sigmaScale γ ι i r) ^ 2 := by
    have hinv_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, hsqrt]
    calc
      ((Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i r) ^ 2 +
          ((Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i r) ^ 2 =
          (Real.sqrt 2)⁻¹ ^ 2 *
            ((aux_sigmaScale γ ι i r) ^ 2 + (aux_sigmaScale γ ι i r) ^ 2) := by ring
      _ = (Real.sqrt 2)⁻¹ ^ 2 * (2 * (aux_sigmaScale γ ι i r) ^ 2) := by ring
      _ = (2 : ℝ)⁻¹ * (2 * (aux_sigmaScale γ ι i r) ^ 2) := by rw [hinv_sq]
      _ = (aux_sigmaScale γ ι i r) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
end Auto
