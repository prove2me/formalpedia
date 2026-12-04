-- Prove2me | solution 1 for VHC.minCover_iff_gatedMaxIndependent
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:06:27.726834+00:00
-- url     : https://prove2.me/submissions/672b6417-a100-4756-a15e-de9398ef0bf1

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

open VHC
open Finset

private theorem comp_cover {S I : Finset ℕ} {E : List (ℕ × ℕ)}
    (hI : IsIndependent S E I) : IsVertexCover S E (S \ I) := by
  refine ⟨sdiff_subset, ?_⟩
  intro e he h₁ h₂
  by_cases h : e.1 ∈ I
  · exact Or.inr (mem_sdiff.mpr ⟨h₂, fun h' => hI.2 e he ⟨h,h'⟩⟩)
  · exact Or.inl (mem_sdiff.mpr ⟨h₁,h⟩)

private theorem comp_indep {S X : Finset ℕ} {E : List (ℕ × ℕ)}
    (hX : IsVertexCover S E X) : IsIndependent S E (S \ X) := by
  refine ⟨sdiff_subset, ?_⟩
  rintro e he ⟨ha,hb⟩
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  exact (hX.2 e he ha hb).elim ha' hb'

private theorem comp_opt {S : Finset ℕ} {E : List (ℕ × ℕ)} {v : ℕ} (hv : v ∈ S) :
    InMinVertexCover S E v ↔
      ∃ I, IsIndependent S E I ∧ v ∉ I ∧ ∀ J, IsIndependent S E J → J.card ≤ I.card := by
  constructor
  · rintro ⟨X,hX,hvX,hmin⟩
    refine ⟨S \ X, comp_indep hX, fun h => (mem_sdiff.mp h).2 hvX, ?_⟩
    intro J hJ
    have h := hmin _ (comp_cover hJ)
    rw [card_sdiff_of_subset hJ.1] at h
    rw [card_sdiff_of_subset hX.1]
    have := card_le_card hJ.1
    omega
  · rintro ⟨I,hI,hvI,hmax⟩
    refine ⟨S \ I, comp_cover hI, mem_sdiff.mpr ⟨hv,hvI⟩, ?_⟩
    intro X hX
    have h := hmax _ (comp_indep hX)
    rw [card_sdiff_of_subset hX.1] at h
    rw [card_sdiff_of_subset hI.1]
    have := card_le_card hX.1
    omega

/-- Add a two-vertex edge a--b and join a to the distinguished old vertex v. -/
theorem solution (S : Finset ℕ) (E : List (ℕ × ℕ)) (v a b : ℕ)
    (hv : v ∈ S) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    InMinVertexCover S E v ↔ InMaxIndependent (insert a (insert b S))
      ((a,b) :: (a,v) :: E.filter (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))) a := by
  let T := insert a (insert b S)
  let F := (a,b) :: (a,v) :: E.filter (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))
  have liftOld (I : Finset ℕ) (hI : IsIndependent S E I) (x : ℕ)
      (hx : x = b ∨ (x = a ∧ v ∉ I)) : IsIndependent T F (insert x I) := by
    have hba : b ≠ a := Ne.symm hab
    have hva : v ≠ a := fun h => ha (h ▸ hv)
    have ax : a ∉ I := fun h => ha (hI.1 h)
    have bx : b ∉ I := fun h => hb (hI.1 h)
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · rcases hx with rfl | ⟨rfl,_⟩ <;> simp [T]
      · exact mem_insert_of_mem (mem_insert_of_mem (hI.1 hz))
    · intro e he
      simp only [F, List.mem_cons, List.mem_filter, decide_eq_true_eq] at he
      rcases he with rfl | rfl | ⟨he,h₁,h₂⟩
      · rcases hx with rfl | ⟨rfl,_⟩ <;> simp_all
      · rcases hx with rfl | ⟨rfl,hvI⟩ <;> simp_all
      · have xout : x ∉ S := hx.elim (fun h => h ▸ hb) (fun h => h.1 ▸ ha)
        rintro ⟨h1,h2⟩
        exact hI.2 e he ⟨(mem_insert.mp h1).resolve_left (fun h => xout (h ▸ h₁)),
          (mem_insert.mp h2).resolve_left (fun h => xout (h ▸ h₂))⟩
  have proj (J : Finset ℕ) (hJ : IsIndependent T F J) : IsIndependent S E (J ∩ S) := by
    refine ⟨inter_subset_right, ?_⟩
    rintro e he ⟨h1,h2⟩
    obtain ⟨hj1,hs1⟩ := mem_inter.mp h1
    obtain ⟨hj2,hs2⟩ := mem_inter.mp h2
    exact hJ.2 e (by simp [F, he, hs1, hs2]) ⟨hj1,hj2⟩
  have size (J : Finset ℕ) (hJ : IsIndependent T F J) : J.card ≤ (J ∩ S).card + 1 := by
    have edge := hJ.2 (a,b) (by simp [F])
    change ¬(a ∈ J ∧ b ∈ J) at edge
    have sub : J ⊆ insert (if a ∈ J then a else b) (J ∩ S) := by
      intro z hz
      have hzT := hJ.1 hz
      rcases (show z = a ∨ z = b ∨ z ∈ S by simpa [T] using hzT) with rfl | rfl | hs
      · simp [hz]
      · have hna : a ∉ J := fun h => edge ⟨h,hz⟩
        simp [hna]
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hz,hs⟩)
    exact (card_le_card sub).trans (card_insert_le _ _)
  rw [comp_opt hv]
  constructor
  · rintro ⟨I,hI,hvI,hmax⟩
    refine ⟨insert a I,liftOld I hI a (Or.inr ⟨rfl,hvI⟩),mem_insert_self _ _,?_⟩
    intro J hJ
    rw [card_insert_of_notMem (show a ∉ I from fun h => ha (hI.1 h))]
    exact (size J hJ).trans (Nat.add_le_add_right (hmax _ (proj J hJ)) 1)
  · rintro ⟨J,hJ,haJ,hmax⟩
    refine ⟨J ∩ S,proj J hJ,?_,?_⟩
    · exact fun h => hJ.2 (a,v) (by simp [F]) ⟨haJ,(mem_inter.mp h).1⟩
    · intro I hI
      have h := hmax _ (liftOld I hI b (Or.inl rfl))
      rw [card_insert_of_notMem (show b ∉ I from fun hi => hb (hI.1 hi))] at h
      have := size J hJ
      omega
