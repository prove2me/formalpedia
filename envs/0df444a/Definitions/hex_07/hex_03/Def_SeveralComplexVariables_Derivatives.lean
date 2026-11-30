-- Prove2me | Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
-- name    : SeveralComplexVariables_Derivatives
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:21:36.084784+00:00
-- url     : https://prove2.me/theorems/07036ef9-d075-44ee-b21e-4f39dca71545
-- title:
--   Derivatives
-- statement:
--   Definitions and structural lemmas for Derivatives, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
namespace SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
def partialDeriv (i : ι) (f : (ι → ℂ) → F) (z : ι → ℂ) : F :=
  deriv (fun w => f (update z i w)) (z i)
theorem hasDerivAt_update_of_differentiableAt {f : (ι → ℂ) → F} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (i : ι) :
    HasDerivAt (fun w => f (update z i w)) (fderiv ℂ f z (Pi.single i 1)) (z i) := by
  have hf' : HasFDerivAt f (fderiv ℂ f z) (update z i (z i)) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (z i) (hasDerivAt_update z i (z i))
theorem partialDeriv_eq_fderiv {f : (ι → ℂ) → F} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (i : ι) :
    partialDeriv i f z = fderiv ℂ f z (Pi.single i 1) :=
  (hasDerivAt_update_of_differentiableAt hf i).deriv
variable [CompleteSpace F]
theorem _root_.AnalyticOnNhd.partialDeriv {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (i : ι) :
    AnalyticOnNhd ℂ (partialDeriv i f) U := by
  intro z hz
  have ha : AnalyticAt ℂ (fun w => fderiv ℂ f w (Pi.single i 1)) z := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using!
      ((ContinuousLinearMap.apply ℂ F (Pi.single i (1 : ℂ))).analyticAt
        (fderiv ℂ f z)).comp_of_eq (hf z hz).fderiv rfl
  apply ha.congr
  filter_upwards [hU.eventually_mem hz] with w hw
  exact (partialDeriv_eq_fderiv (hf w hw).differentiableAt i).symm
def iteratedPartialDeriv : List ι → ((ι → ℂ) → F) → (ι → ℂ) → F
  | [], f => f
  | i :: is, f => partialDeriv i (iteratedPartialDeriv is f)
theorem _root_.AnalyticOnNhd.iteratedPartialDeriv {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (is : List ι) :
    AnalyticOnNhd ℂ (iteratedPartialDeriv is f) U := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact ih.partialDeriv hU i
def complexJacobian {κ : Type*} (f : (ι → ℂ) → (κ → ℂ)) (z : ι → ℂ) : Matrix κ ι ℂ :=
  fun j i => partialDeriv i (fun w => f w j) z
end SeveralComplexVariables
end


