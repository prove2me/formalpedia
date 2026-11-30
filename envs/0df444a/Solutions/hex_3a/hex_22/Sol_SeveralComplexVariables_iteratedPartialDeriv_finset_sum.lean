-- Prove2me | solution 1 for SeveralComplexVariables.iteratedPartialDeriv_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:37.334397+00:00
-- url     : https://prove2.me/submissions/447b17f5-d87f-4b95-99d0-60e1d0cd57b5

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Theorems.hex_3f.hex_98.Thm_SeveralComplexVariables_partialDeriv_congr
public import Theorems.hex_1c.hex_aa.Thm_SeveralComplexVariables_partialDeriv_finset_sum

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution {α : Type*} {U : Set (ι → ℂ)}
    {f : α → (ι → ℂ) → F} (t : Finset α) (hf : ∀ a ∈ t, AnalyticOnNhd ℂ (f a) U)
    (hU : IsOpen U) (is : List ι) :
    EqOn (iteratedPartialDeriv is (fun z => ∑ a ∈ t, f a z))
      (fun z => ∑ a ∈ t, iteratedPartialDeriv is (f a) z) U := by
  induction is with
  | nil => intro z hz; rfl
  | cons i is ih =>
    intro z hz
    change partialDeriv i (iteratedPartialDeriv is (fun w => ∑ a ∈ t, f a w)) z = _
    have heq : iteratedPartialDeriv is (fun w => ∑ a ∈ t, f a w) =ᶠ[𝓝 z]
        (fun w => ∑ a ∈ t, iteratedPartialDeriv is (f a) w) :=
      (hU.eventually_mem hz).mono (fun w hw => ih hw)
    rw [partialDeriv_congr heq i]
    exact partialDeriv_finset_sum t
      (fun a ha => ((hf a ha).iteratedPartialDeriv hU is z hz).differentiableAt) i
end SeveralComplexVariables
