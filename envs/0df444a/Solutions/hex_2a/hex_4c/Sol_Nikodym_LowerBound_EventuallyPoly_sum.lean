-- Prove2me | solution 1 for Nikodym.LowerBound.EventuallyPoly.sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:53:48.123832+00:00
-- url     : https://prove2.me/submissions/8ea567f9-a742-4d4a-84b1-246b915966c4

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_4b.hex_6f.Thm_Nikodym_LowerBound_EventuallyPoly_const
import Theorems.hex_97.hex_ee.Thm_Nikodym_LowerBound_EventuallyPoly_add
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly
namespace Nikodym.LowerBound.EventuallyPoly
theorem _root_.solution {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℚ} (hf : ∀ i ∈ s, EventuallyPoly (f i)) :
    EventuallyPoly (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
end Nikodym.LowerBound.EventuallyPoly
