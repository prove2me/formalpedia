-- Prove2me | solution 1 for BourgainUnion.Euclidean.Route.finite_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:53:01.019627+00:00
-- url     : https://prove2.me/submissions/1466912e-c80f-46e9-8794-e989a8d75f1b

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Theorems.hex_f3.hex_bc.Thm_BourgainUnion_Euclidean_Route_one_set_extension
import Theorems.hex_e4.hex_de.Thm_BourgainUnion_Euclidean_lemma_4_8

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

open BourgainUnion.Euclidean

namespace AVGFin

lemma isEuclidean_mono {X : Type*} [PseudoMetricSpace X] {B B' : Set X} (h : B' ⊆ B)
    (hB : IsEuclidean B) : IsEuclidean B' := by
  obtain ⟨f, hf⟩ := hB
  refine ⟨fun x => f (Set.inclusion h x), Isometry.of_dist_eq (fun x y => ?_)⟩
  rw [hf.dist_eq]; rfl

lemma stable {X : Type*} [PseudoMetricSpace X] :
    RestrictionStable (fun (_ : Set X) (B : Set X) => IsEuclidean B) := by
  intro Y B Y' B' hP _ hB' _
  exact isEuclidean_mono hB' hP

end AVGFin

theorem solution (X : Type*) [PseudoMetricSpace X] [Fintype X] (k : ℕ) (hk : 1 ≤ k)
    (U : Fin k → Set X) (hU : Covers U) (hE : ∀ i, IsEuclidean (U i))
    (i : Fin k) (hi : (U i).Nonempty) (f : X → H2) (hf : LipOn 1 f (U i)) :
    ∃ F : X → H2, Set.EqOn F f (U i) ∧ LipOn ((k:ℝ) ^ (141/125 : ℝ)) F Set.univ := by
  classical
  -- the parameters
  set t : ℝ := 266/125 with htdef
  set s : ℝ := 391/250 with hsdef
  have ht : (1:ℝ) ≤ t := by norm_num [htdef]
  have hs : (1:ℝ) ≤ s := by norm_num [hsdef]
  have hs2 : (2:ℝ) ≤ s ^ 2 := by norm_num [hsdef]
  have hts : Real.pi / 2 ≤ (t ^ 2 - 1) * (s ^ 2 - 2) := by
    have := Real.pi_lt_d4
    norm_num [htdef, hsdef]
    linarith
  have hpermit := Route.one_set_extension (X := X) t s ht hs hs2 hts
  -- the partition of the complement of U i
  let C : Fin k → Set X := fun j => U j \ (U i ∪ ⋃ l ∈ {l : Fin k | l < j}, U l)
  let J : Finset (Fin k) := Finset.univ.filter (fun j => (C j).Nonempty)
  let m := J.card
  let e : Fin m ≃ J := J.equivFin.symm
  let B : Fin m → Set X := fun r => C (e r)
  have hiJ : i ∉ J := by
    intro h
    simp only [J, Finset.mem_filter] at h
    obtain ⟨x, hx1, hx2⟩ := h.2
    exact hx2 (Or.inl hx1)
  have hm : m + 1 ≤ k := by
    have hsub : J ⊆ Finset.univ.erase i := by
      intro j hj; exact Finset.mem_erase.mpr ⟨fun h => hiJ (h ▸ hj), Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  have hpart : PartitionComplement (U i) B := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨j0, hj0⟩ := hU x
        -- minimal index containing x
        let S : Finset (Fin k) := Finset.univ.filter (fun j => x ∈ U j)
        have hSne : S.Nonempty := ⟨j0, by simp [S, hj0]⟩
        let j := S.min' hSne
        have hjS : j ∈ S := S.min'_mem hSne
        have hxj : x ∈ U j := (Finset.mem_filter.mp hjS).2
        have hxC : x ∈ C j := by
          refine ⟨hxj, ?_⟩
          rintro (h | h)
          · exact hx h
          · simp only [Set.mem_iUnion, Set.mem_setOf_eq] at h
            obtain ⟨l, hl, hxl⟩ := h
            have : j ≤ l := S.min'_le l (by simp [S, hxl])
            exact absurd hl (not_lt.mpr this)
        have hjJ : j ∈ J := by simp only [J, Finset.mem_filter]; exact ⟨Finset.mem_univ _, x, hxC⟩
        refine ⟨e.symm ⟨j, hjJ⟩, ?_⟩
        simp only [B, Equiv.apply_symm_apply]
        exact hxC
      · rintro ⟨r, hr⟩ hx
        exact hr.2 (Or.inl hx)
    · intro r
      have := (e r).2
      simp only [J, Finset.mem_filter] at this
      exact this.2
    · intro r r' hrr'
      have hne : (e r : Fin k) ≠ (e r' : Fin k) := by
        intro h; apply hrr'; apply e.injective; exact Subtype.ext h
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [B, C] at hx hx'
      rcases lt_or_gt_of_ne hne with h | h
      · apply hx'.2; right
        simp only [Set.mem_iUnion, Set.mem_setOf_eq]; exact ⟨e r, h, hx.1⟩
      · apply hx.2; right
        simp only [Set.mem_iUnion, Set.mem_setOf_eq]; exact ⟨e r', h, hx'.1⟩
  have hP : ∀ r, (fun (_ : Set X) (B : Set X) => IsEuclidean B) Set.univ (B r) := by
    intro r
    exact AVGFin.isEuclidean_mono (fun x hx => hx.1) (hE (e r))
  have hmain := lemma_4_8 (fun (_ : Set X) (B : Set X) => IsEuclidean B) t s ht hs
    AVGFin.stable hpermit (U i) hi m B hpart hP
  have hη : max (t - 1) (2 * (s - 1)) = (141/125 : ℝ) := by norm_num [htdef, hsdef]
  simp only [hη] at hmain
  obtain ⟨hext, -, hpow⟩ := hmain
  obtain ⟨F, hFeq, hFlip⟩ := hext f hf
  refine ⟨F, hFeq, ?_⟩
  have hbound : productFactor (141/125 : ℝ) m ≤ (k:ℝ) ^ (141/125 : ℝ) := by
    refine le_trans (hpow (by norm_num)) ?_
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact_mod_cast hm
  intro x hx y hy
  exact le_trans (hFlip x hx y hy) (mul_le_mul_of_nonneg_right hbound dist_nonneg)
