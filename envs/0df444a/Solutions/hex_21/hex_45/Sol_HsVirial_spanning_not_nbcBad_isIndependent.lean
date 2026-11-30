-- Prove2me | solution 1 for HsVirial.spanning_not_nbcBad_isIndependent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:21.218894+00:00
-- url     : https://prove2.me/submissions/92f63395-097d-4770-9220-6f3bbb2c50b8

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution {M : Matroid α} {A : Finset α}
    (hA : A ∈ spanningSubsets M) (hbad : ¬IsNBCBad M A) :
    M.Indep (A : Set α) := by
  classical
  by_contra hI
  have hground : (A : Set α) ⊆ M.E :=
    (mem_spanningSubsets hA).subset_ground
  have hdep : M.Dep (A : Set α) := ⟨hI, hground⟩
  obtain ⟨C, hCA, hC⟩ :=
    (Matroid.dep_iff_superset_isCircuit hground).mp hdep
  have hC_nonempty : C.Nonempty := by
    rcases hC.nonempty with ⟨e, he⟩
    exact ⟨e, by simpa using he⟩
  let C' : Finset α := hC.finite.toFinset
  have hC' : M.IsCircuit (C' : Set α) := by
    simpa [C', hC.finite.coe_toFinset] using hC
  have hC'_nonempty : C'.Nonempty := by
    rw [← Finset.coe_nonempty]
    simpa [C', hC.finite.coe_toFinset] using hC_nonempty
  let e := C'.max' hC'_nonempty
  have heC : e ∈ C' := C'.max'_mem hC'_nonempty
  have hmax : ∀ f ∈ C', f ≤ e := fun f hf => C'.le_max' f hf
  have hsub : ((C'.erase e : Finset α) : Set α) ⊆ (A : Set α) := by
    intro x hx
    apply hCA
    apply (hC.finite.mem_toFinset).mp
    exact Finset.mem_of_mem_erase hx
  have hc : IsNBCandidate M A e := ⟨C', hC', heC, hmax, hsub⟩
  exact hbad ⟨e, mem_nbcCandidates.mpr ⟨nbcCandidate_mem_ground hc, hc⟩⟩
end HsVirial
