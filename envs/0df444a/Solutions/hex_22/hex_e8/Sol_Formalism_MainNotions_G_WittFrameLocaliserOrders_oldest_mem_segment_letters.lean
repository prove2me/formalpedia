-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.oldest_mem_segment_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:06.844193+00:00
-- url     : https://prove2.me/submissions/5b9c1fa0-34c1-496d-a3e8-4f9286d7575c

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_f3.hex_d2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_getD_mem_list
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) (L₁ N₁ : ℕ) (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r)
    (j x : ℤ) (hx : x ∈ Fr.letters j) (hW : ¬ Fr.IsW j x) : Fr.oldest j x ∈ Fr.letters j := by
  have hmono : ∀ i, i < r → Fr.fr (j - 1) 0 ≤ Fr.fr (j - 1) i := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih => intro hi; exact le_trans (ih (by omega)) (le_of_lt (hV.2.2.1 (j - 1) i hi))
  have hx' := hx
  unfold Frames.letters at hx'
  rw [Finset.mem_filter, Finset.mem_Icc] at hx'
  have hWx : Fr.fr (j - 1) (r - 1) < x := by
    unfold Frames.IsW at hW
    omega
  have hy0 : Fr.fr (j - 1) (r - 1) ∈ (Fr.letters j).filter (fun z => Even z ∧ z < x) := by
    rw [Finset.mem_filter]
    refine ⟨?_, (hV.2.2.2.2.1 (j - 1) (r - 1) (by omega)).2, hWx⟩
    unfold Frames.letters
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hmono (r - 1) (by omega), by omega⟩, (hV.2.2.2.2.1 (j - 1) (r - 1) (by omega)).1⟩
  have hlen : 0 < (((Fr.letters j).filter fun z => Even z ∧ z < x).sort (· ≤ ·)).length := by
    apply List.length_pos_of_mem (a := Fr.fr (j - 1) (r - 1))
    rw [Finset.mem_sort]
    exact hy0
  have h : Fr.oldest j x ∈ ((Fr.letters j).filter fun z => Even z ∧ z < x).sort (· ≤ ·) :=
    getD_mem_list _ r hr hlen
  rw [Finset.mem_sort] at h
  exact (Finset.mem_filter.1 h).1
end Formalism.MainNotions.G.WittFrameLocaliserOrders
