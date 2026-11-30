-- Prove2me | solution 1 for Auto.aux_reduction_finite_integral_bridge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:45:05.864135+00:00
-- url     : https://prove2.me/submissions/e406712c-b69d-4e77-a346-01043be64dd5

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_68.hex_3d.Thm_Auto_aux_reduction_integrable_finset_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {α : Type*} (Q : Finset α)
    (C : ℝ) (rho H : ℝ → ℝ) (B : α → ℝ → ℝ)
    (_hC : 0 ≤ C) (hrho : ∀ p, 0 ≤ rho p) (hH : ∀ p, 0 ≤ H p)
    (hbound : ∀ p, H p ≤ C * ∑ q ∈ Q, B q p)
    (hint : ∀ q ∈ Q, Integrable (fun p : ℝ => rho p * B q p)) :
    (∫ p : ℝ, rho p * H p) ≤
      C * ∑ q ∈ Q, ∫ p : ℝ, rho p * B q p := by
  classical
  let S : ℝ → ℝ := fun p => ∑ q ∈ Q, rho p * B q p
  have hS : Integrable S := by
    dsimp [S]
    exact aux_reduction_integrable_finset_sum Q (fun q p => rho p * B q p) hint
  have hpoint (p : ℝ) : rho p * H p ≤ C * S p := by
    have h := mul_le_mul_of_nonneg_left (hbound p) (hrho p)
    change rho p * H p ≤ rho p * (C * ∑ q ∈ Q, B q p) at h
    calc
      rho p * H p ≤ rho p * (C * ∑ q ∈ Q, B q p) := h
      _ = C * (rho p * ∑ q ∈ Q, B q p) := by ring
      _ = C * ∑ q ∈ Q, rho p * B q p := by rw [Finset.mul_sum]
      _ = C * S p := by rfl
  have hleft (p : ℝ) : 0 ≤ rho p * H p := mul_nonneg (hrho p) (hH p)
  calc
    (∫ p : ℝ, rho p * H p) ≤ ∫ p : ℝ, C * S p :=
      integral_mono_of_nonneg (ae_of_all _ hleft) (hS.const_mul C)
        (ae_of_all _ hpoint)
    _ = C * (∫ p : ℝ, S p) := by rw [integral_const_mul]
    _ = C * ∑ q ∈ Q, ∫ p : ℝ, rho p * B q p := by
      rw [show (∫ p : ℝ, S p) = ∑ q ∈ Q, ∫ p : ℝ, rho p * B q p by
        dsimp [S]
        exact integral_finsetSum Q hint]
end Auto
