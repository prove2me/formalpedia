-- Prove2me | Definitions.hex_cc.hex_18.Def_MOAIProbabilityMatroidProphetPivotsBasic
-- name    : MOAIProbabilityMatroidProphetPivotsBasic
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:22:34.041005+00:00
-- url     : https://prove2.me/theorems/cc18e284-f514-54d7-8b13-3643d51a681f
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Pivots.Basic
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Pivots.Basic` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Pivots/Basic.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Mathlib.Combinatorics.Matroid.Closure

namespace OAI

namespace MatroidProphet
namespace Pivots

open Set

variable {α : Type*} {M : Matroid α} {I J : Set α} {e : α}

def support (M : Matroid α) (I : Set α) (e : α) : Set α :=
  ⋂₀ {J | J ⊆ I ∧ e ∈ M.closure J}

lemma support_subset (he : e ∈ M.closure I) : support M I e ⊆ I :=
  Set.sInter_subset_of_mem ⟨Subset.rfl, he⟩

lemma support_subset_of_mem_closure (hJI : J ⊆ I) (he : e ∈ M.closure J) :
    support M I e ⊆ J :=
  Set.sInter_subset_of_mem ⟨hJI, he⟩

lemma mem_closure_support (hI : M.Indep I) (he : e ∈ M.closure I) :
    e ∈ M.closure (support M I e) := by
  rw [support, hI.closure_sInter_eq_biInter_closure_of_forall_subset
    (Js := {J | J ⊆ I ∧ e ∈ M.closure J})
    ⟨I, Subset.rfl, he⟩ (fun _ hJ => hJ.1)]
  exact Set.mem_iInter₂.mpr (fun _ hJ => hJ.2)

lemma mem_closure_iff_support_subset (hI : M.Indep I)
    (he : e ∈ M.closure I) (hJI : J ⊆ I) :
    e ∈ M.closure J ↔ support M I e ⊆ J := by
  constructor
  · exact support_subset_of_mem_closure hJI
  · intro h
    exact M.closure_subset_closure h (mem_closure_support hI he)

lemma support_nonempty (hI : M.Indep I) (he : e ∈ M.closure I)
    (hne : e ∉ M.closure ∅) : (support M I e).Nonempty := by
  by_contra h
  have hem := mem_closure_support hI he
  rw [Set.not_nonempty_iff_eq_empty.mp h] at hem
  exact hne hem

lemma support_unique (hI : M.Indep I) (he : e ∈ M.closure I)
    (hJI : J ⊆ I) (hJe : e ∈ M.closure J)
    (hmin : ∀ K ⊆ I, e ∈ M.closure K → J ⊆ K) : J = support M I e := by
  exact Set.Subset.antisymm
    (hmin _ (support_subset he) (mem_closure_support hI he))
    (support_subset_of_mem_closure hJI hJe)

lemma old_redundant_after_insertions (he : e ∈ M.closure I) (A : Set α) :
    M.closure (insert e (I ∪ A)) = M.closure (I ∪ A) := by
  exact M.closure_insert_eq_of_mem_closure
    (M.closure_subset_closure Set.subset_union_left he)

lemma mem_closure_prefix_iff (hI : M.Indep I) (he : e ∈ M.closure I)
    (time : α → ℕ) (k : ℕ) :
    e ∈ M.closure {x | x ∈ I ∧ time x ≤ k} ↔
      ∀ x ∈ support M I e, time x ≤ k := by
  rw [mem_closure_iff_support_subset hI he (fun _ hx => hx.1)]
  constructor
  · intro h x hx
    exact (h hx).2
  · intro h x hx
    exact ⟨support_subset he hx, h x hx⟩

end Pivots
end MatroidProphet

end OAI


