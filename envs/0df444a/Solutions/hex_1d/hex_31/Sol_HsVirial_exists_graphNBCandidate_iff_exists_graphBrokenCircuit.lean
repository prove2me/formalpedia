-- Prove2me | solution 1 for HsVirial.exists_graphNBCandidate_iff_exists_graphBrokenCircuit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:56.863888+00:00
-- url     : https://prove2.me/submissions/6994cbcd-46f7-4b7c-bbbe-25cb507c1238

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_ac.hex_a7.Thm_HsVirial_graphNBCandidate_has_brokenCircuit
import Theorems.hex_4d.hex_7b.Thm_HsVirial_graphBrokenCircuit_subset_isGraphNBCandidate

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
omit [Fintype V]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {A : Finset (Sym2 V)} :
    (∃ e, IsGraphNBCandidate G A e) ↔
      ∃ B, IsGraphBrokenCircuit G B ∧
        (B : Set (Sym2 V)) ⊆ (A : Set (Sym2 V)) := by
  constructor
  · rintro ⟨e, h⟩
    exact graphNBCandidate_has_brokenCircuit h
  · rintro ⟨B, hB, hBA⟩
    exact graphBrokenCircuit_subset_isGraphNBCandidate hB hBA
end HsVirial
