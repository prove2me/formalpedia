-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_finite_multiset_integral_bridge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:08.631491+00:00
-- url     : https://prove2.me/submissions/340cf016-49a0-4926-8e3a-3aa553cd357f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_62.hex_4e.Thm_Auto_aux_caseThree_scratch_caseThree_integrable_multiset_sum
public import Theorems.hex_f3.hex_a8.Thm_Auto_aux_caseThree_scratch_caseThree_integral_multiset_sum
public import Theorems.hex_51.hex_9c.Thm_Auto_aux_caseThree_scratch_caseThree_mul_multiset_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution {α : Type*}
    (P : Multiset α) (C : ℝ) (rho H : ℝ → ℝ) (B : α → ℝ → ℝ)
    (_hC : 0 ≤ C) (hrho : ∀ p, 0 ≤ rho p) (hH : ∀ p, 0 ≤ H p)
    (hbound : ∀ p, H p ≤ C * (P.map fun q => B q p).sum)
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ => rho p * B q p)) :
    (∫ p : ℝ, rho p * H p) ≤
      C * (P.map fun q => ∫ p : ℝ, rho p * B q p).sum := by
  let S : ℝ → ℝ := fun p => (P.map fun q => rho p * B q p).sum
  have hS : Integrable S := by
    dsimp [S]
    exact scratch_caseThree_integrable_multiset_sum P (fun q p => rho p * B q p) hint
  have hpoint (p : ℝ) : rho p * H p ≤ C * S p := by
    have h := mul_le_mul_of_nonneg_left (hbound p) (hrho p)
    change rho p * H p ≤ rho p * (C * (P.map fun q => B q p).sum) at h
    calc
      rho p * H p ≤ rho p * (C * (P.map fun q => B q p).sum) := h
      _ = C * (rho p * (P.map fun q => B q p).sum) := by ring
      _ = C * S p := by
        dsimp [S]
        rw [scratch_caseThree_mul_multiset_sum]
  have hleft (p : ℝ) : 0 ≤ rho p * H p := mul_nonneg (hrho p) (hH p)
  calc
    (∫ p : ℝ, rho p * H p) ≤ ∫ p : ℝ, C * S p :=
      integral_mono_of_nonneg (ae_of_all _ hleft) (hS.const_mul C)
        (ae_of_all _ hpoint)
    _ = C * (∫ p : ℝ, S p) := by rw [integral_const_mul]
    _ = C * (P.map fun q => ∫ p : ℝ, rho p * B q p).sum := by
      rw [scratch_caseThree_integral_multiset_sum P (fun q p => rho p * B q p) hint]
end Auto.aux_caseThree
