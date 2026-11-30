-- Prove2me | solution 1 for Nikodym.LowerBound.layerCard_eq_sum_slice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:33:46.183368+00:00
-- url     : https://prove2.me/submissions/bde60290-dc01-4872-8727-71b69ba69552

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_4d.hex_80.Thm_Nikodym_LowerBound_mem_slice
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_dc.hex_43.Thm_Nikodym_LowerBound_mem_layer
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (S : Set (Fin (N + 1) → ℕ)) (t : ℕ) :
    layerCard S t = ∑ j ∈ range (t + 1), layerCard (slice S j) (t - j) := by
  classical
  have hmaps : ∀ β ∈ layer S t, β (Fin.last N) ∈ range (t + 1) := by
    intro β hβ
    rw [mem_range, Nat.lt_succ_iff, ← (mem_layer.mp hβ).1]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
  rw [layerCard, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [layerCard]
  refine card_bij' (fun β _ ↦ Fin.init β) (fun a _ ↦ Fin.snoc a j) ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_filter] at hβ
    obtain ⟨hsum, hβS⟩ := mem_layer.mp hβ.1
    refine mem_layer.mpr ⟨?_, ?_⟩
    · rw [Fin.sum_univ_castSucc] at hsum
      change ∑ i, Fin.init β i + β (Fin.last N) = t at hsum
      omega
    · rw [mem_slice, ← hβ.2, Fin.snoc_init_self]
      exact hβS
  · intro a ha
    obtain ⟨hsum, haS⟩ := mem_layer.mp ha
    rw [mem_filter, mem_layer, Fin.snoc_last]
    refine ⟨⟨?_, haS⟩, rfl⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega
  · intro β hβ
    rw [mem_filter] at hβ
    rw [← hβ.2]
    exact Fin.snoc_init_self β
  · intro a _
    exact Fin.init_snoc _ _
end Nikodym.LowerBound
