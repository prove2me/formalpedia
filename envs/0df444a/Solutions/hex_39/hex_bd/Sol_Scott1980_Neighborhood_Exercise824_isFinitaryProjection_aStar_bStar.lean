-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.isFinitaryProjection_aStar_bStar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:51.057694+00:00
-- url     : https://prove2.me/submissions/6ebf261d-ee7e-4a76-ad85-70e03f9b4c8a

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_55.hex_ba.Thm_Scott1980_Neighborhood_Exercise824_fst_mono
import Theorems.hex_99.hex_ea.Thm_Scott1980_Neighborhood_Exercise824_snd_mono
import Theorems.hex_0b.hex_3d.Thm_Scott1980_Neighborhood_Exercise824_isFinitaryProjection_chain
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_ed.hex_74.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iSupDirected
import Theorems.hex_b8.hex_6c.Thm_Scott1980_Neighborhood_isFinitaryProjection_of_sub_eq_self
import Theorems.hex_78.hex_09.Thm_Scott1980_Neighborhood_sub_eq_self_of_isFinitaryProjection
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E))
    (hst : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      IsFinitaryProjection (binOp s a b) ∧ IsFinitaryProjection (binOp t a b)) :
    IsFinitaryProjection (aStar s t) ∧ IsFinitaryProjection (bStar s t) := by
  have hchain := isFinitaryProjection_chain s t hst
  have hsubA : ∀ n, subFilter (((paired s t).iterElem n).fst) = ((paired s t).iterElem n).fst := by
    intro n
    apply toApproxMap_injective
    rw [toApproxMap_subFilter]
    show sub (aOp s t n) = aOp s t n
    exact sub_eq_self_of_isFinitaryProjection (hchain n).1
  have hsubB : ∀ n, subFilter (((paired s t).iterElem n).snd) = ((paired s t).iterElem n).snd := by
    intro n
    apply toApproxMap_injective
    rw [toApproxMap_subFilter]
    show sub (bOp s t n) = bOp s t n
    exact sub_eq_self_of_isFinitaryProjection (hchain n).2
  have hdirA : ∀ i j : ℕ, ∃ k, ((paired s t).iterElem i).fst ≤ ((paired s t).iterElem k).fst ∧
      ((paired s t).iterElem j).fst ≤ ((paired s t).iterElem k).fst :=
    fun i j => ⟨max i j, fst_mono (iterElem_mono (paired s t) (le_max_left i j)),
      fst_mono (iterElem_mono (paired s t) (le_max_right i j))⟩
  have hdirB : ∀ i j : ℕ, ∃ k, ((paired s t).iterElem i).snd ≤ ((paired s t).iterElem k).snd ∧
      ((paired s t).iterElem j).snd ≤ ((paired s t).iterElem k).snd :=
    fun i j => ⟨max i j, snd_mono (iterElem_mono (paired s t) (le_max_left i j)),
      snd_mono (iterElem_mono (paired s t) (le_max_right i j))⟩
  have hdirSubA : ∀ i j : ℕ, ∃ k, subFilter (((paired s t).iterElem i).fst) ≤
      subFilter (((paired s t).iterElem k).fst) ∧
      subFilter (((paired s t).iterElem j).fst) ≤ subFilter (((paired s t).iterElem k).fst) := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := hdirA i j
    exact ⟨k, by rw [hsubA i, hsubA k]; exact hik, by rw [hsubA j, hsubA k]; exact hjk⟩
  have hdirSubB : ∀ i j : ℕ, ∃ k, subFilter (((paired s t).iterElem i).snd) ≤
      subFilter (((paired s t).iterElem k).snd) ∧
      subFilter (((paired s t).iterElem j).snd) ≤ subFilter (((paired s t).iterElem k).snd) := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := hdirB i j
    exact ⟨k, by rw [hsubB i, hsubB k]; exact hik, by rw [hsubB j, hsubB k]; exact hjk⟩
  have hEqA : (paired s t).fixElement.fst =
      iSupDirected (fun n => ((paired s t).iterElem n).fst) hdirA := by
    apply Element.ext
    intro X
    rw [mem_fst, mem_fixElement, mem_iSupDirected]
    constructor
    · rintro ⟨hX, n, hn⟩
      exact ⟨n, mem_fst.mpr ⟨hX, (mem_iterElem (paired s t) n).mpr hn⟩⟩
    · rintro ⟨n, hn⟩
      rw [mem_fst] at hn
      exact ⟨hn.1, n, (mem_iterElem (paired s t) n).mp hn.2⟩
  have hEqB : (paired s t).fixElement.snd =
      iSupDirected (fun n => ((paired s t).iterElem n).snd) hdirB := by
    apply Element.ext
    intro X
    rw [mem_snd, mem_fixElement, mem_iSupDirected]
    constructor
    · rintro ⟨hX, n, hn⟩
      exact ⟨n, mem_snd.mpr ⟨hX, (mem_iterElem (paired s t) n).mpr hn⟩⟩
    · rintro ⟨n, hn⟩
      rw [mem_snd] at hn
      exact ⟨hn.1, n, (mem_iterElem (paired s t) n).mp hn.2⟩
  have hkeyA : subFilter ((paired s t).fixElement.fst) = (paired s t).fixElement.fst := by
    rw [hEqA, subFilter_iSupDirected _ hdirA hdirSubA]
    apply Element.ext
    intro Z
    rw [mem_iSupDirected, mem_iSupDirected]
    simp_rw [hsubA]
  have hkeyB : subFilter ((paired s t).fixElement.snd) = (paired s t).fixElement.snd := by
    rw [hEqB, subFilter_iSupDirected _ hdirB hdirSubB]
    apply Element.ext
    intro Z
    rw [mem_iSupDirected, mem_iSupDirected]
    simp_rw [hsubB]
  refine ⟨?_, ?_⟩
  · show IsFinitaryProjection (toApproxMap (paired s t).fixElement.fst)
    apply isFinitaryProjection_of_sub_eq_self
    rw [← toApproxMap_subFilter, hkeyA]
  · show IsFinitaryProjection (toApproxMap (paired s t).fixElement.snd)
    apply isFinitaryProjection_of_sub_eq_self
    rw [← toApproxMap_subFilter, hkeyB]
end Scott1980.Neighborhood.Exercise824
