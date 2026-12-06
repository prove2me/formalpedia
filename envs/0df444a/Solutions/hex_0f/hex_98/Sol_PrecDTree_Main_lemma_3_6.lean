-- Prove2me | solution 1 for PrecDTree.Main.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:27:22.854677+00:00
-- url     : https://prove2.me/submissions/a6765514-9753-41a5-b8e3-065a2450dc4f

import Mathlib
import Definitions.hex_90.hex_a0.Def_PrecDTree_Main_Sepcover
import Definitions.hex_b5.hex_b1.Def_PrecDTree_Main_Xi

set_option autoImplicit false

namespace PrecDTree.Main

namespace L36

variable {m : ℕ} {H : Type} [DecidableEq H]

theorem cov_mono (S : Fin m → Finset H) {C C' : Finset (Fin m)} (h : C ⊆ C') :
    cov S C ⊆ cov S C' := Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem mem_cov (T : Fin m → H → ℕ) (Hs : Finset H) (pre : List (Fin m)) (t : Fin m) (x : H)
    (ht : t ∈ pre) (hx : x ∈ xi T Hs t) : x ∈ cov (xi T Hs) pre.toFinset := by
  unfold cov
  rw [Finset.mem_biUnion]
  exact ⟨t, List.mem_toFinset.2 ht, hx⟩

theorem block_sub (T : Fin m → H → ℕ) {A B : Finset H} (h : A ⊆ B) (t : Fin m) (v : ℕ) :
    block T A t v ⊆ block T B t v := Finset.filter_subset_filter _ h

theorem walk (le : Fin m → Fin m → Prop) (T : Fin m → H → ℕ) (Hs : Finset H)
    (pre : List (Fin m)) (Hc : Finset H) (D : DTree m H) (S : List (Fin m))
    (hw : SepWalk T Hs.card pre Hc D S) :
    Hc ⊆ Hs → PrecClosedFrom le T pre Hc D →
      (∀ h ∈ Hs \ Hc, h ∈ cov (xi T Hs) pre.toFinset) →
      PrecClosedSeq le S ∧ Hs.card ≤ 4 * (cov (xi T Hs) S.toFinset).card := by
  induction hw with
  | stop pre Hc t c hsmall =>
    intro hsub hpc hcov
    simp only [PrecClosedFrom] at hpc
    refine ⟨hpc.1, ?_⟩
    have hpre : cov (xi T Hs) pre.toFinset ⊆ cov (xi T Hs) (pre ++ [t]).toFinset :=
      cov_mono _ (by intro x; simp only [List.mem_toFinset, List.mem_append]; exact Or.inl)
    by_cases hbig : Hs.card < 4 * (Hs \ Hc).card
    · have : Hs \ Hc ⊆ cov (xi T Hs) (pre ++ [t]).toFinset := fun h hh => hpre (hcov h hh)
      have := Finset.card_le_card this
      omega
    · push Not at hbig
      have hall : Hs ⊆ cov (xi T Hs) (pre ++ [t]).toFinset := by
        intro h hh
        by_cases hc : h ∈ Hc
        · refine mem_cov T Hs _ t h (by simp) ?_
          unfold xi
          rw [Finset.mem_filter]
          refine ⟨hh, ?_⟩
          have hb : block T Hs t (T t h) ⊆ block T Hc t (T t h) ∪ (Hs \ Hc) := by
            intro x hx
            simp only [block, Finset.mem_filter] at hx
            by_cases hxc : x ∈ Hc
            · exact Finset.mem_union_left _ (by simp only [block, Finset.mem_filter]; exact ⟨hxc, hx.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx.1, hxc⟩)
          have h1 := (Finset.card_le_card hb).trans (Finset.card_union_le _ _)
          have h2 := hsmall (T t h)
          omega
        · exact hpre (hcov h (Finset.mem_sdiff.2 ⟨hh, hc⟩))
      have := Finset.card_le_card hall
      omega
  | step pre Hc t c v S hmax hgt hrest ih =>
    intro hsub hpc hcov
    simp only [PrecClosedFrom] at hpc
    have hne : (block T Hc t v).Nonempty := by rw [← Finset.card_pos]; omega
    refine ih ((block_sub T hsub t v).trans (Finset.filter_subset _ _)) (hpc.2 v hne) ?_
    intro h hh
    rw [Finset.mem_sdiff] at hh
    have hpre : cov (xi T Hs) pre.toFinset ⊆ cov (xi T Hs) (pre ++ [t]).toFinset :=
      cov_mono _ (by intro x; simp only [List.mem_toFinset, List.mem_append]; exact Or.inl)
    by_cases hc : h ∈ Hc
    · -- `h` leaves the path here: `T t h ≠ v`
      have hv : T t h ≠ v := fun e => hh.2 (by simp only [block, Finset.mem_filter]; exact ⟨hc, e⟩)
      refine mem_cov T Hs _ t h (by simp) ?_
      unfold xi
      rw [Finset.mem_filter]
      refine ⟨hh.1, ?_⟩
      have hdisj : Disjoint (block T Hs t (T t h)) (block T Hs t v) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [block, Finset.mem_filter] at hx1 hx2
        exact hv (hx1.2.symm.trans hx2.2)
      have hu : block T Hs t (T t h) ∪ block T Hs t v ⊆ Hs :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h1 := Finset.card_le_card hu
      rw [Finset.card_union_of_disjoint hdisj] at h1
      have h2 := Finset.card_le_card (block_sub T hsub t v)
      omega
    · exact hpre (hcov h (Finset.mem_sdiff.2 ⟨hh.1, hc⟩))

theorem seq_set (le : Fin m → Fin m → Prop) (hle : IsPartialOrderRel le) (S : List (Fin m))
    (hS : PrecClosedSeq le S) : PrecClosedSet le S.toFinset := by
  intro x hx y hy
  rw [List.mem_toFinset] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  by_cases hyx : y = S[i]
  · rw [hyx]; exact List.getElem_mem _
  · obtain ⟨j, _, hj⟩ := hS ⟨i, hi⟩ y hy hyx
    rw [← hj]
    exact List.getElem_mem _

theorem main (le : Fin m → Fin m → Prop) (T : Fin m → H → ℕ) (Hs : Finset H)
    (hle : IsPartialOrderRel le) (D : DTree m H) (hD : IsOptimalW le T Hs D) (S : List (Fin m))
    (hS : IsSepcover T Hs D S) (Cstar : Finset (Fin m))
    (hC : IsPCSCOptimal le (xi T Hs) (1 / 4 : ℝ) Cstar) :
    Cstar.card ≤ S.length := by
  obtain ⟨hseq, hcard⟩ := walk le T Hs [] Hs D S hS subset_rfl hD.1.2 (by simp)
  have hU : Uxi T Hs ⊆ Hs := by
    unfold Uxi coverUniverse
    exact Finset.biUnion_subset.2 fun t _ => Finset.filter_subset _ _
  have hfeas : PCSCFeasible le (xi T Hs) (1 / 4 : ℝ) S.toFinset := by
    refine ⟨seq_set le hle S hseq, ?_⟩
    have h1 := Finset.card_le_card hU
    have h2 : (coverUniverse (xi T Hs)).card ≤ 4 * (cov (xi T Hs) S.toFinset).card := by
      have : coverUniverse (xi T Hs) = Uxi T Hs := rfl
      rw [this]; omega
    have h3 : ((coverUniverse (xi T Hs)).card : ℝ) ≤ 4 * ((cov (xi T Hs) S.toFinset).card : ℝ) := by
      exact_mod_cast h2
    linarith
  exact (hC.2 _ hfeas).trans (List.toFinset_card_le S)

end L36

end PrecDTree.Main

open PrecDTree.Main in
theorem solution {m : ℕ} {H : Type} [DecidableEq H] (le : Fin m → Fin m → Prop)
    (T : Fin m → H → ℕ) (Hs : Finset H) (hle : IsPartialOrderRel le) (hid : Identifiable T Hs)
    (hne : Hs.Nonempty) (D : DTree m H) (hD : IsOptimalW le T Hs D) (S : List (Fin m))
    (hS : IsSepcover T Hs D S) (Cstar : Finset (Fin m))
    (hC : IsPCSCOptimal le (xi T Hs) (1 / 4 : ℝ) Cstar) :
    Cstar.card ≤ S.length :=
  L36.main le T Hs hle D hD S hS Cstar hC

#print axioms solution
