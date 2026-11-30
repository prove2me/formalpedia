-- Prove2me | solution 1 for HsVirial.toggle_bad_involutive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:16.797583+00:00
-- url     : https://prove2.me/submissions/96448f60-7dcd-4b26-835e-58863157a7f0

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Theorems.hex_2b.hex_45.Thm_HsVirial_toggleEdge_toggleEdge
import Theorems.hex_dc.hex_91.Thm_HsVirial_leastNBCandidate_toggle_eq
import Theorems.hex_6e.hex_ad.Thm_HsVirial_mem_badSpanningSubsets_iff
import Theorems.hex_cf.hex_1d.Thm_HsVirial_toggle_mem_badSpanningSubsets

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution {M : Matroid α} {A : Finset α}
    (hA : A ∈ badSpanningSubsets M) :
    toggleEdge
        (toggleEdge A (leastNBCandidate M A (mem_badSpanningSubsets hA).2))
        (leastNBCandidate M
          (toggleEdge A (leastNBCandidate M A (mem_badSpanningSubsets hA).2))
          (by
            have hc := leastNBCandidate_isCandidate (mem_badSpanningSubsets hA).2
            exact ⟨_, mem_nbcCandidates.mpr
              ⟨nbcCandidate_mem_ground (candidate_toggleEdge hc),
                candidate_toggleEdge hc⟩⟩)) = A := by
  classical
  let e := leastNBCandidate M A (mem_badSpanningSubsets hA).2
  have hbad' : IsNBCBad M (toggleEdge A e) := by
    exact (mem_badSpanningSubsets_iff.mp
      (toggle_mem_badSpanningSubsets hA)).2
  have heq : leastNBCandidate M (toggleEdge A e) hbad' = e := by
    exact leastNBCandidate_toggle_eq (mem_badSpanningSubsets hA).2
  rw [show leastNBCandidate M (toggleEdge A e)
      (by
        have hc := leastNBCandidate_isCandidate (mem_badSpanningSubsets hA).2
        exact ⟨e, mem_nbcCandidates.mpr
          ⟨nbcCandidate_mem_ground (candidate_toggleEdge hc),
            candidate_toggleEdge hc⟩⟩) = e by
      apply leastNBCandidate_toggle_eq (mem_badSpanningSubsets hA).2]
  exact toggleEdge_toggleEdge A e
end HsVirial
