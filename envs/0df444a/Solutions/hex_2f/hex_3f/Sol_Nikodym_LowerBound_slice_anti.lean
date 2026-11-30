-- Prove2me | solution 1 for Nikodym.LowerBound.slice_anti
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:33:32.612655+00:00
-- url     : https://prove2.me/submissions/ef3245f5-d1d4-4d74-a6fd-eedb3adb2a33

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {S : Set (Fin (N + 1) → ℕ)}
    (hS : ∀ α ∈ S, ∀ β : Fin (N + 1) → ℕ, (∀ i, β i ≤ α i) → β ∈ S) {j j' : ℕ} (h : j ≤ j') :
    slice S j' ⊆ slice S j := by
  intro a ha
  refine hS _ ha _ fun i ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simpa only [Fin.snoc_last] using h
  · simp only [Fin.snoc_castSucc, le_refl]
end Nikodym.LowerBound
