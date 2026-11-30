-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_eq_of_detEq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:48.053633+00:00
-- url     : https://prove2.me/submissions/b8b4db9a-ad13-49d9-8e2f-757f5b7b75d2

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
public import Theorems.hex_7e.hex_82.Thm_SumsDifferences_CoupledForms_Det_of_detCheckP
public import Theorems.hex_7b.hex_8f.Thm_SumsDifferences_CoupledForms_HL_eq_of_det


set_option autoImplicit true
@[expose] public section
public section
open SumsDifferences
open SumsDifferences.CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)}
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {l₁ l₂ : List V4} (h : detEq l₁ l₂ = true) : HL Γ l₁ = HL Γ l₂ := by
  simp only [detEq, detAll, Bool.and_eq_true, List.all_eq_true] at h
  exact HL_eq_of_det (fun f hf => Det_of_detCheckP hinj (h.1 f hf))
    (fun f hf => Det_of_detCheckP hinj (h.2 f hf))
end SumsDifferences.CoupledForms
