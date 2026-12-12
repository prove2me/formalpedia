-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.le_pred_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:06:05.084589+00:00
-- url     : https://prove2.me/submissions/e51f79be-de2a-4c41-9f07-90e85db53398

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
section Geo
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
private theorem false_of_mem_between_adjacent_of_pairwise_lt (L : List ℤ) (hs : L.Pairwise (· < ·)) (a b : ℕ) (hb : b < L.length)
    (hab : b = a + 1) (y : ℤ) (hy : y ∈ L) (h1 : L[a]'(by omega) < y) (h2 : y < L[b]) : False := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
  have hp := List.pairwise_iff_getElem.1 hs
  rcases Nat.lt_or_ge k b with h | h
  · rcases Nat.lt_or_ge k a with h' | h'
    · exact lt_asymm h1 (hp k a hk (by omega) h')
    · have : k = a := by omega
      subst this
      exact lt_irrefl _ h1
  · rcases Nat.lt_or_ge b k with h' | h'
    · exact lt_asymm h2 (hp b k hb hk h')
    · have : k = b := by omega
      subst this
      exact lt_irrefl _ h2
private theorem false_of_mem_gt_last_of_pairwise_lt (L : List ℤ) (hs : L.Pairwise (· < ·)) (a : ℕ) (ha : a + 1 = L.length)
    (y : ℤ) (hy : y ∈ L) (h1 : L[a]'(by omega) < y) : False := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
  have hp := List.pairwise_iff_getElem.1 hs
  rcases Nat.lt_or_ge k a with h | h
  · exact lt_asymm h1 (hp k a hk (by omega) h)
  · have : k = a := by omega
    subst this
    exact lt_irrefl _ h1
end Geo
end Formalism.MainNotions.PairMembershipBlocks
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (u : ℕ) (h1 : 1 ≤ u) (hu : u < (Fr.LLset j).card + r)
    (y : ℤ) (hy : y ∈ Fr.letters j) :
    y ≤ posU Fr (Fr.LLset j).card j (u - 1) ↔ y < posU Fr (Fr.LLset j).card j u := by
  classical
  obtain ⟨hJ, hper, hmono, hgap, hpos, hnot, hLL, hN1, hold⟩ := hV
  set N := (Fr.LLset j).card with hNdef
  set L := (Fr.LLset j).sort (· ≤ ·) with hLdef
  have hLlen : L.length = N := Finset.length_sort _
  have hsorted : L.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hNr : r ≤ N := (hLL j).1
  have hLpos : ∀ k (hk : k < N), llPos Fr j k = L[k]'(by omega) := fun k hk => by
    unfold llPos
    rw [← hLdef, List.getD_eq_getElem]
  have hLmem : ∀ k (hk : k < N), L[k]'(by omega) ∈ Fr.LLset j := fun k hk =>
    (Finset.mem_sort _).1 (List.getElem_mem _)
  have hLLb : ∀ z ∈ Fr.LLset j, Fr.fr (j - 1) (r - 1) < z ∧ z < Fr.fr j 0 := fun z hz =>
    Finset.mem_Ioo.1 (Finset.mem_filter.1 hz).1
  have hinLL : ∀ z ∈ Fr.letters j, Fr.fr (j - 1) (r - 1) < z → z < Fr.fr j 0 → z ∈ Fr.LLset j :=
    fun z hz h1 h2 => Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨h1, h2⟩, (Finset.mem_filter.1 hz).2⟩
  have key : posU Fr N j (u - 1) < posU Fr N j u ∧
      ∀ z ∈ Fr.letters j, posU Fr N j (u - 1) < z → z < posU Fr N j u → False := by
    by_cases hu1 : u < N
    · have hpu : posU Fr N j u = L[u]'(by omega) := by
        unfold posU
        rw [if_pos hu1, hLpos u hu1]
      have hpu1 : posU Fr N j (u - 1) = L[u - 1]'(by omega) := by
        unfold posU
        rw [if_pos (by omega), hLpos (u - 1) (by omega)]
      rw [hpu, hpu1]
      refine ⟨List.pairwise_iff_getElem.1 hsorted _ _ _ _ (by omega), fun z hz hz1 hz2 => ?_⟩
      have hzLL := hinLL z hz (lt_trans (hLLb _ (hLmem (u - 1) (by omega))).1 hz1)
        (lt_trans hz2 (hLLb _ (hLmem u hu1)).2)
      exact false_of_mem_between_adjacent_of_pairwise_lt L hsorted (u - 1) u (by omega) (by omega) z ((Finset.mem_sort _).2 hzLL) hz1 hz2
    · by_cases hu2 : u = N
      · have hpu : posU Fr N j u = Fr.fr j 0 := by
          unfold posU
          rw [if_neg hu1, show u - N = 0 by omega]
        have hpu1 : posU Fr N j (u - 1) = L[u - 1]'(by omega) := by
          unfold posU
          rw [if_pos (by omega), hLpos (u - 1) (by omega)]
        rw [hpu, hpu1]
        refine ⟨(hLLb _ (hLmem (u - 1) (by omega))).2, fun z hz hz1 hz2 => ?_⟩
        have hzLL := hinLL z hz (lt_trans (hLLb _ (hLmem (u - 1) (by omega))).1 hz1) hz2
        exact false_of_mem_gt_last_of_pairwise_lt L hsorted (u - 1) (by omega) z ((Finset.mem_sort _).2 hzLL) hz1
      · have hpu : posU Fr N j u = Fr.fr j (u - N) := by
          unfold posU
          rw [if_neg hu1]
        have hpu1 : posU Fr N j (u - 1) = Fr.fr j (u - 1 - N) := by
          unfold posU
          rw [if_neg (by omega)]
        rw [hpu, hpu1]
        have hi : u - 1 - N + 1 = u - N := by omega
        have hir : u - 1 - N + 1 < r := by omega
        refine ⟨by rw [← hi]; exact hmono j _ hir, fun z hz hz1 hz2 => ?_⟩
        exact hnot j (u - 1 - N) z hir hz1 (by rw [hi]; exact hz2) (Finset.mem_filter.1 hz).2
  constructor
  · intro hle
    exact lt_of_le_of_lt hle key.1
  · intro hlt
    by_contra hgt
    push_neg at hgt
    exact key.2 y hy hgt hlt
end Formalism.MainNotions.PairMembershipBlocks
