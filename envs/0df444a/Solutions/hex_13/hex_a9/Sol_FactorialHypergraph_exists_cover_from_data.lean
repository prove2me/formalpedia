-- Prove2me | solution 1 for FactorialHypergraph.exists_cover_from_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:39:46.254343+00:00
-- url     : https://prove2.me/submissions/c9c47430-38dd-4d57-b018-2307d44bd3af

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_7f.hex_c0.Thm_FactorialHypergraph_mem_fiber
import Theorems.hex_61.hex_7f.Thm_FactorialHypergraph_pair_mem_fiber


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L : ℕ} (I : Finset ℕ) (q : ℕ → ℕ) (U : Finset ℕ) (r : ℕ → ℕ)
    (hI : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L ∧ (q i).Prime ∧ q i ∣ fq i ∧ L < q i ∧ q i < L.factorial)
    (hqinj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → q i ≠ q j)
    (hU : U = (V L) \ (I.biUnion (fun i => ({i, i + 2} : Finset ℕ))))
    (hr : ∀ k ∈ U, (r k).Prime ∧ L < r k ∧ r k < L.factorial)
    (hrinj : ∀ k ∈ U, ∀ l ∈ U, k ≠ l → r k ≠ r l)
    (hqr : ∀ i ∈ I, ∀ k ∈ U, q i ≠ r k) :
    ∃ C : RainbowCover L,
      C.weight = (∑ i ∈ I, Real.log (q i)) + (∑ k ∈ U, Real.log (r k)) := by
  classical
  set B : Finset ℕ := I.biUnion (fun i => ({i, i + 2} : Finset ℕ)) with hB
  have hUV : U ⊆ V L := by rw [hU]; exact Finset.sdiff_subset
  -- the residue attached to each colour
  set res : ℕ → ℕ := fun p =>
    (∑ i ∈ I.filter (fun i => q i = p), i.factorial)
      + (∑ k ∈ U.filter (fun k => r k = p), k.factorial) with hres
  have hresq : ∀ i ∈ I, res (q i) = i.factorial := by
    intro i hi
    have h1 : I.filter (fun j => q j = q i) = {i} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hi, rfl⟩, ?_⟩
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra hne
      exact hqinj j hj.1 i hi hne hj.2
    have h2 : U.filter (fun k => r k = q i) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      intro k hk hcon
      exact hqr i hi k hk hcon.symm
    simp [hres, h1, h2]
  have hresr : ∀ k ∈ U, res (r k) = k.factorial := by
    intro k hk
    have h1 : I.filter (fun i => q i = r k) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      intro i hi hcon
      exact hqr i hi k hk hcon
    have h2 : U.filter (fun l => r l = r k) = {k} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hk, rfl⟩, ?_⟩
      intro l hl
      rw [Finset.mem_filter] at hl
      by_contra hne
      exact hrinj l hl.1 k hk hne hl.2
    simp [hres, h1, h2]
  -- the two families of colours are disjoint
  have hdisj : Disjoint (I.image q) (U.image r) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, hik⟩ := Finset.mem_image.mp hx'
    exact hqr i hi k hk hik.symm
  set Q : Finset ℕ := I.image q ∪ U.image r with hQ
  have hQmem : ∀ p ∈ Q, (∃ i ∈ I, q i = p) ∨ (∃ k ∈ U, r k = p) := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Or.inl (Finset.mem_image.mp h)
    · exact Or.inr (Finset.mem_image.mp h)
  refine ⟨⟨Q, res, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases hQmem p hp with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · exact (hI i hi).2.2.1
    · exact (hr k hk).1
  · intro p hp
    rcases hQmem p hp with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · exact (hI i hi).2.2.2.2.1
    · exact (hr k hk).2.1
  · intro p hp
    rcases hQmem p hp with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · exact (hI i hi).2.2.2.2.2
    · exact (hr k hk).2.2
  · intro p hp
    rcases hQmem p hp with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · obtain ⟨hi2, hiL, _, hdvd, _⟩ := hI i hi
      refine ⟨i, ?_⟩
      rw [hresq i hi]
      exact (pair_mem_fiber hdvd hi2 hiL).1
    · refine ⟨k, ?_⟩
      rw [hresr k hk]
      exact mem_fiber.mpr ⟨hUV hk, Nat.ModEq.refl _⟩
  · intro x hx
    by_cases hxB : x ∈ B
    · rw [hB, Finset.mem_biUnion] at hxB
      obtain ⟨i, hi, hxi⟩ := hxB
      obtain ⟨hi2, hiL, _, hdvd, _⟩ := hI i hi
      refine ⟨q i, Finset.mem_union_left _ (Finset.mem_image_of_mem q hi), ?_⟩
      rw [hresq i hi]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
      rcases hxi with rfl | rfl
      · exact (pair_mem_fiber hdvd hi2 hiL).1
      · exact (pair_mem_fiber hdvd hi2 hiL).2
    · have hxU : x ∈ U := by rw [hU]; exact Finset.mem_sdiff.mpr ⟨hx, hxB⟩
      refine ⟨r x, Finset.mem_union_right _ (Finset.mem_image_of_mem r hxU), ?_⟩
      rw [hresr x hxU]
      exact mem_fiber.mpr ⟨hx, Nat.ModEq.refl _⟩
  · show ∑ p ∈ Q, Real.log p = _
    rw [hQ, Finset.sum_union hdisj,
      Finset.sum_image (fun i hi j hj hij => by
        by_contra hne; exact hqinj i hi j hj hne hij),
      Finset.sum_image (fun k hk l hl hkl => by
        by_contra hne; exact hrinj k hk l hl hne hkl)]
end FactorialHypergraph
