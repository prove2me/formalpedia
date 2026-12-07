-- Prove2me | solution 1 for PolymatroidCover.lemma_3_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:17:37.795745+00:00
-- url     : https://prove2.me/submissions/47c73399-4c4f-492e-98cb-f9d797222bdf

import Mathlib
import Definitions.hex_13.hex_d6.Def_PolymatroidCover_IsPolymatroid
import Definitions.hex_31.hex_71.Def_PolymatroidCover_IsValidColoring
import Definitions.hex_fa.hex_fa.Def_PolymatroidCover_Iter
import Definitions.hex_8d.hex_34.Def_PolymatroidCover_IsValidSeq
import Definitions.hex_38.hex_45.Def_PolymatroidCover_collapseColoring

open PolymatroidCover

-- corollary-3-6 (accepted proof)
theorem pc36_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc36_insert_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (e : Fin n) (Y : Finset (Fin n)) : f (insert e Y) ≤ f Y + f {e} := by
  have := hf.2.2 Y {e}
  rw [Finset.union_comm, ← Finset.insert_eq] at this
  omega

theorem pc36_subadd {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (W Z : Finset (Fin n)) : f (W ∪ Z) ≤ f W + ∑ e ∈ Z, f {e} := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert e Z he ih =>
    rw [Finset.sum_insert he, Finset.union_insert]
    have := pc36_insert_le f hf e (W ∪ Z)
    omega

theorem pc36_marg_anti {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y V : Finset (Fin n)) (hYV : Y ⊆ V) :
    marg f {a} V ≤ marg f {a} Y := by
  unfold marg
  have h1 := hf.2.2 ({a} ∪ Y) V
  have h2 : f Y ≤ f (({a} ∪ Y) ∩ V) :=
    hf.2.1 _ _ (fun x hx => Finset.mem_inter.2 ⟨Finset.mem_union_right _ hx, hYV hx⟩)
  have h3 : ({a} ∪ Y) ∪ V = {a} ∪ V := by
    rw [Finset.union_assoc, Finset.union_eq_right.2 hYV]
  rw [h3] at h1
  omega

theorem pc36_marg_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y : Finset (Fin n)) : marg f {a} Y ≤ f {a} := by
  unfold marg
  have := pc36_insert_le f hf a Y
  rw [← Finset.insert_eq]
  omega

theorem pc36_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc36_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc36_lemma_3_5 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅) :
    marg f {a} (addSet T j ∪ col j) = (f {a} : ℤ) := by
  set W := addSet T j ∪ blockSet T j with hW
  set D := col j \ blockSet T j with hD
  have hloopa := hloop a
  have haW : a ∉ W := by
    intro ha
    have := hpair.2
    unfold marg at this
    rw [← hW, Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at this
    omega
  have haS : a ∉ col j := by
    intro ha
    rcases hpair.1 with hb | rfl
    · unfold blockUnion at hb
      rw [pc36_mem_foldr] at hb
      obtain ⟨s, hs, has⟩ := hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have hsub := (hT t ht).2.1.1 has
      rw [Finset.mem_sdiff] at hsub
      by_cases hc : (T[t]'ht).color = j
      · exact haW (Finset.mem_union_right _
          (pc36_mem_blockSet T j _ (List.getElem_mem ht) hc a has))
      · exact Finset.disjoint_left.1 (hcol.1 _ _ hc) hsub.1 ha
    · apply hh
      rw [← hcol.2.1]
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩
  set V := D ∪ W with hV
  have haV : a ∉ V := by
    rw [hV, Finset.mem_union, not_or]
    exact ⟨fun h' => haS (Finset.mem_sdiff.1 h').1, haW⟩
  have hWV : W ⊆ V := Finset.subset_union_right
  -- minimizer inequality at X = D
  have hmin := hR.2.1 D (subset_refl _)
  simp only [deficCond, defic, Finset.empty_union] at hmin
  have e1 : D ∪ insert a W = insert a V := by
    rw [hV, Finset.union_insert]
  rw [e1, sub_self] at hmin
  rw [Finset.sum_insert haV, Finset.sum_insert haW] at hmin
  have hpa := hpair.2
  unfold marg at hpa
  rw [← hW, ← Finset.insert_eq] at hpa
  have hsub := pc36_subadd f hf W (V \ W)
  rw [Finset.union_sdiff_of_subset hWV] at hsub
  have hsum := Finset.sum_sdiff hWV (f := fun e => (f {e} : ℤ))
  have hsub' : (f V : ℤ) ≤ f W + ∑ e ∈ V \ W, (f {e} : ℤ) := by exact_mod_cast hsub
  have hmV : marg f {a} V = f {a} := by
    have := pc36_marg_le f hf a V
    unfold marg at this ⊢
    rw [← Finset.insert_eq] at this ⊢
    linarith
  have hYV : addSet T j ∪ col j ⊆ V := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · by_cases hb : x ∈ blockSet T j
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hb⟩)
  have := pc36_marg_anti f hf a _ _ hYV
  have := pc36_marg_le f hf a (addSet T j ∪ col j)
  linarith

theorem pc36_indep_subset {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (I J : Finset (Fin n)) (hI : IsIndep f I) (hJI : J ⊆ I) : IsIndep f J := by
  unfold IsIndep at hI ⊢
  have h1 := pc36_subadd f hf J (I \ J)
  rw [Finset.union_sdiff_of_subset hJI] at h1
  have h2 := pc36_subadd f hf ∅ J
  rw [Finset.empty_union, hf.1] at h2
  have h3 := Finset.sum_sdiff hJI (f := fun e => f {e})
  omega

theorem pc36_valid {n k : ℕ} (f : Finset (Fin n) → ℕ) (S : Finset (Fin n))
    (col col' : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col) (a : Fin n) (j : Fin k)
    (hmem : ∀ r x, x ∈ col' r ↔ (x = a ∧ r = j) ∨ (x ≠ a ∧ x ∈ col r))
    (hind : ∀ r, IsIndep f (col' r)) : IsValidColoring f (insert a S) col' := by
  refine ⟨fun r s hrs => Finset.disjoint_left.2 fun x hx hx' => ?_, ?_, hind⟩
  · rw [hmem] at hx hx'
    rcases hx with ⟨rfl, rfl⟩ | ⟨hxa, hx⟩
    · rcases hx' with ⟨-, rfl⟩ | ⟨hxa, -⟩
      · exact hrs rfl
      · exact hxa rfl
    · rcases hx' with ⟨h', -⟩ | ⟨-, hx'⟩
      · exact hxa h'
      · exact Finset.disjoint_left.1 (hcol.1 r s hrs) hx hx'
  · ext x
    rw [← hcol.2.1, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, hmem]
    constructor
    · rintro ⟨r, ⟨rfl, -⟩ | ⟨-, hx⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hx⟩
    · rintro (rfl | ⟨r, hx⟩)
      · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hxa : x = a
        · exact ⟨j, Or.inl ⟨hxa, rfl⟩⟩
        · exact ⟨r, Or.inr ⟨hxa, hx⟩⟩

theorem pc312_cor36 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅) :
    (a = h → IsValidColoring f (insert h S) (addColoring col h j)) ∧
      (a ≠ h → ∀ (i' : ℕ) (hi' : i' < T.length), a ∈ (T[i']'hi').block →
        IsValidColoring f S (collapseColoring col a j (T[i']'hi').color)) := by
  have h35 := pc36_lemma_3_5 f hf hloop S col hcol h hh T hT a j hpair hR
  have hmC : marg f {a} (col j) = f {a} := by
    have := pc36_marg_anti f hf a (col j) (addSet T j ∪ col j) Finset.subset_union_right
    have := pc36_marg_le f hf a (col j)
    linarith
  have hloopa := hloop a
  have haC : a ∉ col j := by
    intro ha
    unfold marg at hmC
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at hmC
    omega
  have hinsC : IsIndep f (insert a (col j)) := by
    have hj := hcol.2.2 j
    unfold IsIndep at hj ⊢
    unfold marg at hmC
    rw [← Finset.insert_eq] at hmC
    rw [Finset.sum_insert haC]
    omega
  have hinS : ∀ r, a ∈ col r → a ∈ S := fun r har => by
    rw [← hcol.2.1]; exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, har⟩
  refine ⟨fun hah => ?_, fun hah i' hi' ha => ?_⟩
  · subst hah
    refine pc36_valid f S col _ hcol a j (fun r x => ?_) (fun r => ?_)
    · unfold addColoring
      split_ifs with hr
      · subst hr
        rw [Finset.mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨fun hxa => haC (hxa ▸ hx), hx⟩
        · rintro (⟨rfl, -⟩ | ⟨-, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr hx
      · constructor
        · intro hx
          exact Or.inr ⟨fun hxa => hh (hinS r (hxa ▸ hx)), hx⟩
        · rintro (⟨-, hrj⟩ | ⟨-, hx⟩)
          · exact absurd hrj hr
          · exact hx
    · unfold addColoring
      split_ifs with hr
      · exact hinsC
      · exact hcol.2.2 r
  · set j' := (T[i']'hi').color with hj'
    have haj' : a ∈ col j' := (Finset.mem_sdiff.1 ((hT i' hi').2.1.1 ha)).1
    have hjj' : j ≠ j' := fun e => haC (e ▸ haj')
    have haS : a ∈ S := hinS j' haj'
    have hnot : ∀ r, r ≠ j' → a ∉ col r := fun r hr har =>
      Finset.disjoint_left.1 (hcol.1 r j' hr) har haj'
    have := pc36_valid f S col (collapseColoring col a j j') hcol a j (fun r x => ?_) (fun r => ?_)
    · rwa [Finset.insert_eq_of_mem haS] at this
    · unfold collapseColoring
      split_ifs with hr hr'
      · subst hr
        rw [Finset.mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨fun hxa => haC (hxa ▸ hx), hx⟩
        · rintro (⟨rfl, -⟩ | ⟨-, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr hx
      · subst hr'
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨hxa, hx⟩
          exact Or.inr ⟨hxa, hx⟩
        · rintro (⟨-, hrj⟩ | h')
          · exact absurd hrj hr
          · exact h'
      · constructor
        · intro hx
          exact Or.inr ⟨fun hxa => hnot r hr' (hxa ▸ hx), hx⟩
        · rintro (⟨-, hrj⟩ | ⟨-, hx⟩)
          · exact absurd hrj hr
          · exact hx
    · unfold collapseColoring
      split_ifs with hr hr'
      · exact hinsC
      · exact pc36_indep_subset f hf _ _ (hcol.2.2 j') (Finset.erase_subset _ _)
      · exact hcol.2.2 r

-- lemma-3-7 (accepted proof)
theorem pc39_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc39_insert_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (e : Fin n) (Y : Finset (Fin n)) : f (insert e Y) ≤ f Y + f {e} := by
  have := hf.2.2 Y {e}
  rw [Finset.union_comm, ← Finset.insert_eq] at this
  omega

theorem pc39_subadd {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (W Z : Finset (Fin n)) : f (W ∪ Z) ≤ f W + ∑ e ∈ Z, f {e} := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert e Z he ih =>
    rw [Finset.sum_insert he, Finset.union_insert]
    have := pc39_insert_le f hf e (W ∪ Z)
    omega

theorem pc39_marg_anti {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y V : Finset (Fin n)) (hYV : Y ⊆ V) :
    marg f {a} V ≤ marg f {a} Y := by
  unfold marg
  have h1 := hf.2.2 ({a} ∪ Y) V
  have h2 : f Y ≤ f (({a} ∪ Y) ∩ V) :=
    hf.2.1 _ _ (fun x hx => Finset.mem_inter.2 ⟨Finset.mem_union_right _ hx, hYV hx⟩)
  have h3 : ({a} ∪ Y) ∪ V = {a} ∪ V := by
    rw [Finset.union_assoc, Finset.union_eq_right.2 hYV]
  rw [h3] at h1
  omega

theorem pc39_marg_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y : Finset (Fin n)) : marg f {a} Y ≤ f {a} := by
  unfold marg
  have := pc39_insert_le f hf a Y
  rw [← Finset.insert_eq]
  omega

theorem pc39_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc39_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc39_lemma_3_5 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅) :
    marg f {a} (addSet T j ∪ col j) = (f {a} : ℤ) := by
  set W := addSet T j ∪ blockSet T j with hW
  set D := col j \ blockSet T j with hD
  have hloopa := hloop a
  have haW : a ∉ W := by
    intro ha
    have := hpair.2
    unfold marg at this
    rw [← hW, Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at this
    omega
  have haS : a ∉ col j := by
    intro ha
    rcases hpair.1 with hb | rfl
    · unfold blockUnion at hb
      rw [pc39_mem_foldr] at hb
      obtain ⟨s, hs, has⟩ := hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have hsub := (hT t ht).2.1.1 has
      rw [Finset.mem_sdiff] at hsub
      by_cases hc : (T[t]'ht).color = j
      · exact haW (Finset.mem_union_right _
          (pc39_mem_blockSet T j _ (List.getElem_mem ht) hc a has))
      · exact Finset.disjoint_left.1 (hcol.1 _ _ hc) hsub.1 ha
    · apply hh
      rw [← hcol.2.1]
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩
  set V := D ∪ W with hV
  have haV : a ∉ V := by
    rw [hV, Finset.mem_union, not_or]
    exact ⟨fun h' => haS (Finset.mem_sdiff.1 h').1, haW⟩
  have hWV : W ⊆ V := Finset.subset_union_right
  -- minimizer inequality at X = D
  have hmin := hR.2.1 D (subset_refl _)
  simp only [deficCond, defic, Finset.empty_union] at hmin
  have e1 : D ∪ insert a W = insert a V := by
    rw [hV, Finset.union_insert]
  rw [e1, sub_self] at hmin
  rw [Finset.sum_insert haV, Finset.sum_insert haW] at hmin
  have hpa := hpair.2
  unfold marg at hpa
  rw [← hW, ← Finset.insert_eq] at hpa
  have hsub := pc39_subadd f hf W (V \ W)
  rw [Finset.union_sdiff_of_subset hWV] at hsub
  have hsum := Finset.sum_sdiff hWV (f := fun e => (f {e} : ℤ))
  have hsub' : (f V : ℤ) ≤ f W + ∑ e ∈ V \ W, (f {e} : ℤ) := by exact_mod_cast hsub
  have hmV : marg f {a} V = f {a} := by
    have := pc39_marg_le f hf a V
    unfold marg at this ⊢
    rw [← Finset.insert_eq] at this ⊢
    linarith
  have hYV : addSet T j ∪ col j ⊆ V := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · by_cases hb : x ∈ blockSet T j
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hb⟩)
  have := pc39_marg_anti f hf a _ _ hYV
  have := pc39_marg_le f hf a (addSet T j ∪ col j)
  linarith


theorem pc39_addSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    addSet (L ++ [x]) j = if x.color = j then insert x.add (addSet L j) else addSet L j := by
  unfold addSet
  by_cases hc : x.color = j
  · ext y; simp [List.filter_append, hc]
  · simp [List.filter_append, hc]

theorem pc39_addSet_take {n k : ℕ} (T : List (Layer n k)) (m : ℕ) (j : Fin k) :
    addSet (T.take m) j ⊆ addSet T j := by
  intro y hy
  unfold addSet at hy ⊢
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hy ⊢
  obtain ⟨x, ⟨hx, hc⟩, rfl⟩ := hy
  exact ⟨x, ⟨List.mem_of_mem_take hx, hc⟩, rfl⟩

theorem pc39_blockSet_take {n k : ℕ} (f : Finset (Fin n) → ℕ) (h : Fin n)
    (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (m : ℕ) (j : Fin k) : blockSet (T.take m) j ⊆ col j := by
  intro y hy
  unfold blockSet at hy
  rw [pc39_mem_foldr] at hy
  obtain ⟨s, hs, hys⟩ := hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  obtain ⟨hxT, hc⟩ := List.mem_filter.1 hx
  obtain ⟨s, hs', rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hxT)
  have := (hT s hs').2.1.1 hys
  simp only [decide_eq_true_eq] at hc
  rw [hc] at this
  exact (Finset.mem_sdiff.1 this).1

theorem pc39_defic_insert {n : ℕ} (f : Finset (Fin n) → ℕ) (hloop : ∀ e : Fin n, 0 < f {e})
    (a : Fin n) (Z : Finset (Fin n)) (hm : marg f {a} Z = (f {a} : ℤ)) :
    a ∉ Z ∧ defic f (insert a Z) = defic f Z := by
  have haZ : a ∉ Z := by
    intro ha
    unfold marg at hm
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at hm
    have := hloop a
    omega
  refine ⟨haZ, ?_⟩
  unfold marg at hm
  rw [← Finset.insert_eq] at hm
  unfold defic
  rw [Finset.sum_insert haZ]
  linarith

theorem pc39_claim {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    ∀ (t : ℕ) (ht : t < i'), (T[t]'(ht.trans hi')).color = j →
      IsMinimalMinimizer
        (fun X => deficCond f X (addSet (T.take (t + 1)) j ∪ blockSet (T.take t) j))
        (insert a (col j) \ blockSet (T.take t) j)
        (T[t]'(ht.trans hi')).block := by
  intro t ht hc
  have htT : t < T.length := ht.trans hi'
  have h35 := pc39_lemma_3_5 f hf hloop S col hcol h hh T hT a j hpair hR
  obtain ⟨-, hB, -⟩ := hT t htT
  have htake : T.take (t + 1) = T.take t ++ [T[t]'htT] := by
    rw [List.take_add_one, List.getElem?_eq_getElem htT]; rfl
  have hC : insert (T[t]'htT).add (addSet (T.take t) (T[t]'htT).color ∪
      blockSet (T.take t) (T[t]'htT).color) =
      addSet (T.take (t + 1)) j ∪ blockSet (T.take t) j := by
    rw [htake, pc39_addSet_snoc, if_pos hc, hc, Finset.insert_union]
  unfold IsBlockingSet at hB
  rw [hC, hc] at hB
  set C := addSet (T.take (t + 1)) j ∪ blockSet (T.take t) j with hCdef
  set B := blockSet (T.take t) j
  obtain ⟨hRD, hmin, hminl⟩ := hB
  refine ⟨hRD.trans (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) le_rfl), ?_, hminl⟩
  intro X hX
  have hY : X.erase a ⊆ col j \ B := by
    intro y hy
    obtain ⟨hya, hyX⟩ := Finset.mem_erase.1 hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 (hX hyX)
    exact Finset.mem_sdiff.2 ⟨(Finset.mem_insert.1 hy1).resolve_left hya, hy2⟩
  have h1 := hmin _ hY
  by_cases haX : a ∈ X
  · have hsub : X.erase a ∪ C ⊆ addSet T j ∪ col j := by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.1 (hY hy)).1
      · rcases Finset.mem_union.1 hy with hy | hy
        · exact Finset.mem_union_left _ (pc39_addSet_take T _ j hy)
        · exact Finset.mem_union_right _ (pc39_blockSet_take f h col T hT t j hy)
    have hm : marg f {a} (X.erase a ∪ C) = (f {a} : ℤ) :=
      le_antisymm (pc39_marg_le f hf a _) (h35 ▸ pc39_marg_anti f hf a _ _ hsub)
    have hd := (pc39_defic_insert f hloop a _ hm).2
    have hXe : X ∪ C = insert a (X.erase a ∪ C) := by
      rw [← Finset.insert_union, Finset.insert_erase haX]
    simp only [deficCond] at h1 ⊢
    rw [hXe, hd]
    exact h1
  · rwa [Finset.erase_eq_of_notMem haX] at h1

theorem pc38_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc38_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc38_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc38_addSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    addSet (L ++ [x]) j = if x.color = j then insert x.add (addSet L j) else addSet L j := by
  unfold addSet
  by_cases hc : x.color = j
  · ext y; simp [List.filter_append, hc]
  · simp [List.filter_append, hc]

theorem pc38_claim {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    ∀ (t : ℕ) (ht : t < i'), (T[t]'(ht.trans hi')).color = (T[i']'hi').color →
      IsMinimalMinimizer
        (fun X => deficCond f X
          (addSet (T.take (t + 1)) (T[i']'hi').color ∪ blockSet (T.take t) (T[i']'hi').color))
        ((col (T[i']'hi').color).erase a \ blockSet (T.take t) (T[i']'hi').color)
        (T[t]'(ht.trans hi')).block := by
  intro t ht hc
  have htl : t < T.length := ht.trans hi'
  obtain ⟨-, ⟨hRD, hRmin, hRminl⟩, -⟩ := hT t htl
  obtain ⟨-, ⟨hD', -, -⟩, -⟩ := hT i' hi'
  rw [hc] at hRD hRmin hRminl
  -- a is not in T[t].block: T[t].block ⊆ B^{<i'} while T[i'].block avoids it
  have hat : a ∉ (T[t]'htl).block := by
    intro hmem
    have h1 : a ∈ blockSet (T.take i') (T[i']'hi').color :=
      pc38_mem_blockSet _ _ (T[t]'htl)
        (by rw [List.mem_iff_getElem]; exact ⟨t, by simp; omega, by simp⟩) hc a hmem
    exact (Finset.mem_sdiff.1 (hD' ha)).2 h1
  have hset : addSet (T.take (t + 1)) (T[i']'hi').color ∪ blockSet (T.take t) (T[i']'hi').color
      = insert (T[t]'htl).add (addSet (T.take t) (T[i']'hi').color ∪
          blockSet (T.take t) (T[i']'hi').color) := by
    rw [List.take_add_one, List.getElem?_eq_getElem htl, Option.toList_some, pc38_addSet_snoc,
      if_pos hc, Finset.insert_union]
  simp only [hset]
  have hsub : (col (T[i']'hi').color).erase a \ blockSet (T.take t) (T[i']'hi').color ⊆
      col (T[i']'hi').color \ blockSet (T.take t) (T[i']'hi').color :=
    Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) le_rfl
  refine ⟨?_, fun X hX => hRmin X (hX.trans hsub), hRminl⟩
  intro x hx
  have hx' := hRD hx
  rw [Finset.mem_sdiff] at hx' ⊢
  exact ⟨Finset.mem_erase.2 ⟨fun hxa => hat (hxa ▸ hx), hx'.1⟩, hx'.2⟩

theorem pc312_lem37 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    IsValidSeq f h (collapseColoring col a j (T[i']'hi').color) (T.take i') := by
  intro t ht
  have hti : t < i' := by simp at ht; omega
  have htT : t < T.length := hti.trans hi'
  have hget : (T.take i')[t]'ht = T[t]'htT := by simp
  have htk : (T.take i').take t = T.take t := by rw [List.take_take]; congr 1; omega
  rw [hget, htk]
  obtain ⟨hV1, hV2, hne⟩ := hT t htT
  refine ⟨hV1, ?_, hne⟩
  have htake : T.take (t + 1) = T.take t ++ [T[t]'htT] := by
    rw [List.take_add_one, List.getElem?_eq_getElem htT]; rfl
  have hC : insert (T[t]'htT).add (addSet (T.take t) (T[t]'htT).color ∪
      blockSet (T.take t) (T[t]'htT).color) =
      addSet (T.take (t + 1)) (T[t]'htT).color ∪ blockSet (T.take t) (T[t]'htT).color := by
    rw [htake, pc39_addSet_snoc, if_pos rfl, Finset.insert_union]
  unfold IsBlockingSet
  rw [hC]
  by_cases hcj : (T[t]'htT).color = j
  · have := pc39_claim f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha t hti hcj
    rw [hcj]
    unfold collapseColoring
    rw [if_pos rfl]
    exact this
  · by_cases hcj' : (T[t]'htT).color = (T[i']'hi').color
    · have := pc38_claim f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha t hti hcj'
      have hj : (T[i']'hi').color ≠ j := hcj' ▸ hcj
      rw [hcj']
      unfold collapseColoring
      rw [if_neg hj, if_pos rfl]
      exact this
    · unfold IsBlockingSet at hV2
      rw [hC] at hV2
      simp only [collapseColoring, if_neg hcj, if_neg hcj']
      exact hV2

-- corollary-3-10 (accepted proof)
theorem pc312_cor310 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    IsAddingPair f h (T.take i') (T[i']'hi').add (T[i']'hi').color := (hT i' hi').1

theorem pc312_validSeq_snoc {n k : ℕ} (f : Finset (Fin n) → ℕ) (h : Fin n)
    (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (R : Finset (Fin n)) (hpair : IsAddingPair f h T a j)
    (hR : IsBlockingSet f col T a j R) (hne : R.Nonempty) :
    IsValidSeq f h col (T ++ [(⟨a, j, R⟩ : Layer n k)]) := by
  intro t ht
  simp only [List.length_append, List.length_singleton] at ht
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
  · have e1 : (T ++ [(⟨a, j, R⟩ : Layer n k)]).take t = T.take t := List.take_append_of_le_length ht'.le
    have e2 : (T ++ [(⟨a, j, R⟩ : Layer n k)])[t]'(by simp; omega) = T[t]'ht' := List.getElem_append_left ht'
    rw [e1, e2]
    exact hT t ht'
  · have e1 : (T ++ [(⟨a, j, R⟩ : Layer n k)]).take T.length = T := by simp
    have e2 : (T ++ [(⟨a, j, R⟩ : Layer n k)])[T.length]'(by simp) = ⟨a, j, R⟩ := by simp
    rw [e1, e2]
    exact ⟨hpair, hR, hne⟩

theorem pc312_step6 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (hloop : ∀ e : Fin n, 0 < f {e}) (S : Finset (Fin n)) (h : Fin n) (hh : h ∉ S)
    (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (a : Fin n) (j : Fin k)
    (out : Outcome n k) (hs : Step6 f h col T a j out) :
    IsValidColoring f S col → IsValidSeq f h col T → IsAddingPair f h T a j →
      (∀ col' T', out = .next col' T' → IsValidColoring f S col' ∧ IsValidSeq f h col' T') ∧
        ∀ col', out = .done col' → IsValidColoring f (insert h S) col' := by
  induction hs with
  | build col T a j R hR hne =>
    intro hcol hT hpair
    refine ⟨fun c T' he => ?_, fun c he => (by cases he)⟩
    cases he
    exact ⟨hcol, pc312_validSeq_snoc f h col T hT a j R hpair hR hne⟩
  | finish col T a j hR hah =>
    intro hcol hT hpair
    refine ⟨fun c T' he => (by cases he), fun c he => ?_⟩
    cases he
    exact (pc312_cor36 f hf hloop S col hcol h hh T hT a j hpair hR).1 hah
  | collapse col T a j i' hi' out hR hah ha _ ih =>
    intro hcol hT hpair
    exact ih ((pc312_cor36 f hf hloop S col hcol h hh T hT a j hpair hR).2 hah i' hi' ha)
      (pc312_lem37 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha)
      (pc312_cor310 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha)

-- lemma-3-11 (accepted proof)
theorem pc311_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc311_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc311_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc311_submod {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (Q X Y : Finset (Fin n)) :
    deficCond f (X ∩ Y) Q + deficCond f (X ∪ Y) Q ≤ deficCond f X Q + deficCond f Y Q := by
  unfold deficCond defic
  have h1 : (X ∪ Q) ∩ (Y ∪ Q) = X ∩ Y ∪ Q := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have h2 : (X ∪ Q) ∪ (Y ∪ Q) = X ∪ Y ∪ Q := by
    ext x; simp only [Finset.mem_union]; tauto
  have hs := hf.2.2 (X ∪ Q) (Y ∪ Q)
  rw [h1, h2] at hs
  have hsum := Finset.sum_union_inter (s₁ := X ∪ Q) (s₂ := Y ∪ Q) (f := fun e => (f {e} : ℤ))
  rw [h1, h2] at hsum
  have hs' : (f (X ∩ Y ∪ Q) : ℤ) + f (X ∪ Y ∪ Q) ≤ f (X ∪ Q) + f (Y ∪ Q) := by exact_mod_cast hs
  linarith

theorem pc313_lem311 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block)
    (R' : Finset (Fin n))
    (hR' : IsBlockingSet f (collapseColoring col a j (T[i']'hi').color) (T.take i')
      (T[i']'hi').add (T[i']'hi').color R') :
    R'.card < (T[i']'hi').block.card := by
  set L := T[i']'hi' with hL
  -- j ≠ c(T^{i'}): otherwise a ∈ B_j and f(a | A_j ∪ B_j) = 0 < f(a)
  have hjj : L.color ≠ j := by
    intro hc
    have hmem : a ∈ addSet T j ∪ blockSet T j :=
      Finset.mem_union_right _ (pc311_mem_blockSet T j L (List.getElem_mem hi') hc a ha)
    have h2 := hpair.2
    unfold marg at h2
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hmem)] at h2
    have := hloop a
    omega
  have hcolj : collapseColoring col a j L.color L.color = (col L.color).erase a := by
    simp [collapseColoring, hjj]
  obtain ⟨-, ⟨hBD, hBmin, -⟩, -⟩ := hT i' hi'
  obtain ⟨hRD, hRmin, hRminl⟩ := hR'
  rw [hcolj] at hRD hRmin
  set g := fun X => deficCond f X (insert L.add (addSet (T.take i') L.color ∪
    blockSet (T.take i') L.color)) with hg
  set D := col L.color \ blockSet (T.take i') L.color with hD
  have hD' : (col L.color).erase a \ blockSet (T.take i') L.color ⊆ D :=
    Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) le_rfl
  have hsm := pc311_submod f hf (insert L.add (addSet (T.take i') L.color ∪
    blockSet (T.take i') L.color)) R' L.block
  have h1 : g L.block ≤ g (R' ∪ L.block) :=
    hBmin _ (Finset.union_subset (hRD.trans hD') hBD)
  have h2 : g R' ≤ g (R' ∩ L.block) :=
    hRmin _ ((Finset.inter_subset_left).trans hRD)
  have heq : R' ∩ L.block = R' :=
    hRminl _ Finset.inter_subset_left (by simp only [hg] at h1 h2 ⊢; linarith)
  have hsub : R' ⊆ L.block.erase a := by
    intro x hx
    have hxB : x ∈ L.block := by
      rw [← heq] at hx; exact (Finset.mem_inter.1 hx).2
    have hxa : x ≠ a := by
      intro hxa
      have := hRD hx
      simp [hxa] at this
    exact Finset.mem_erase.2 ⟨hxa, hxB⟩
  calc R'.card ≤ (L.block.erase a).card := Finset.card_le_card hsub
    _ < L.block.card := Finset.card_erase_lt_of_mem ha

theorem pc313_step6_shape {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (hloop : ∀ e : Fin n, 0 < f {e}) (S : Finset (Fin n)) (h : Fin n) (hh : h ∉ S)
    (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (a : Fin n) (j : Fin k)
    (out : Outcome n k) (hs : Step6 f h col T a j out) :
    IsValidColoring f S col → IsValidSeq f h col T → IsAddingPair f h T a j →
      ∀ col' T', out = .next col' T' →
        (∃ R, IsBlockingSet f col T a j R ∧ T' = T ++ [(⟨a, j, R⟩ : Layer n k)]) ∨
        (∃ (i : ℕ) (hi : i < T.length) (L : Layer n k),
          T' = T.take i ++ [L] ∧ L.block.card < (T[i]'hi).block.card) := by
  induction hs with
  | build col T a j R hR hne =>
    intro _ _ _ c T' he
    cases he
    exact Or.inl ⟨R, hR, rfl⟩
  | finish col T a j hR hah =>
    intro _ _ _ c T' he
    cases he
  | collapse col T a j i' hi' out hR hah ha hs' ih =>
    intro hcol hT hpair c T' he
    have hcol' := (pc312_cor36 f hf hloop S col hcol h hh T hT a j hpair hR).2 hah i' hi' ha
    have hT' := pc312_lem37 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha
    have hp' := pc312_cor310 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha
    right
    rcases ih hcol' hT' hp' c T' he with ⟨R, hRb, hR'⟩ | ⟨i, hi, L, hT'eq, hlt⟩
    · exact ⟨i', hi', ⟨(T[i']'hi').add, (T[i']'hi').color, R⟩, hR',
        pc313_lem311 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha R hRb⟩
    · have hi2 : i < i' := by simp at hi; omega
      refine ⟨i, by omega, L, ?_, ?_⟩
      · rw [hT'eq, List.take_take, Nat.min_eq_left hi2.le]
      · simpa using hlt

def pc313_phi : ℕ → List ℕ → ℕ
  | _, [] => 0
  | r, b :: bs => 2 ^ (r - b) + pc313_phi (r - b) bs

theorem pc313_phi_lt (bs : List ℕ) (hpos : ∀ b ∈ bs, 1 ≤ b) :
    ∀ r, bs.sum ≤ r → pc313_phi r bs < 2 ^ r := by
  induction bs with
  | nil => intro r _; simp [pc313_phi]
  | cons b bs ih =>
    intro r hr
    simp only [List.sum_cons] at hr
    have hb := hpos b (by simp)
    have := ih (fun x hx => hpos x (by simp [hx])) (r - b) (by omega)
    simp only [pc313_phi]
    have h2 : 2 ^ (r - b) * 2 ≤ 2 ^ r := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem pc313_phi_snoc (bs : List ℕ) (b : ℕ) :
    ∀ r, pc313_phi r bs < pc313_phi r (bs ++ [b]) := by
  induction bs with
  | nil => intro r; simp [pc313_phi]
  | cons c bs ih => intro r; simp only [List.cons_append, pc313_phi]; have := ih (r - c); omega

theorem pc313_phi_cut (bs : List ℕ) (hpos : ∀ b ∈ bs, 1 ≤ b) :
    ∀ r i (hi : i < bs.length) b', bs.sum ≤ r → b' < bs[i] →
      pc313_phi r bs < pc313_phi r (bs.take i ++ [b']) := by
  induction bs with
  | nil => intro r i hi; simp at hi
  | cons c bs ih =>
    intro r i hi b' hr hb'
    simp only [List.sum_cons] at hr
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hb'
      have := pc313_phi_lt bs (fun x hx => hpos x (by simp [hx])) (r - c) (by omega)
      simp only [List.take_zero, List.nil_append, pc313_phi]
      have h2 : 2 ^ (r - c) * 2 ≤ 2 ^ (r - b') := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    | succ i =>
      simp only [List.getElem_cons_succ] at hb'
      simp only [List.take_succ_cons, List.cons_append, pc313_phi]
      have := ih (fun x hx => hpos x (by simp [hx])) (r - c) i (by simpa using hi) b' (by omega) hb'
      omega

theorem pc313_sum_le {n k : ℕ} (f : Finset (Fin n) → ℕ) (S : Finset (Fin n)) (h : Fin n)
    (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col) (T : List (Layer n k))
    (hT : IsValidSeq f h col T) : (T.map (fun x => x.block.card)).sum ≤ n := by
  have hsub : ∀ t (ht : t < T.length),
      (T[t]'ht).block ⊆ col (T[t]'ht).color \ blockSet (T.take t) (T[t]'ht).color :=
    fun t ht => (hT t ht).2.1.1
  have hcolsub : ∀ y ∈ T, y.block ⊆ col y.color := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hy
    exact (hsub s hs).trans Finset.sdiff_subset
  have key : ∀ t ≤ T.length,
      ((T.take t).map (fun x => x.block.card)).sum = (blockUnion (T.take t)).card := by
    intro t
    induction t with
    | zero => intro _; simp [blockUnion]
    | succ t ih =>
      intro ht
      have htT : t < T.length := by omega
      have htake : T.take (t + 1) = T.take t ++ [T[t]'htT] := by
        rw [List.take_add_one, List.getElem?_eq_getElem htT]; rfl
      have hU : blockUnion (T.take t ++ [T[t]'htT]) =
          blockUnion (T.take t) ∪ (T[t]'htT).block := by
        ext e
        simp only [blockUnion, pc36_mem_foldr, Finset.mem_union, List.map_append,
          List.map_singleton, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨s, hs | rfl, he⟩
          · exact Or.inl ⟨s, hs, he⟩
          · exact Or.inr he
        · rintro (⟨s, hs, he⟩ | he)
          · exact ⟨s, Or.inl hs, he⟩
          · exact ⟨_, Or.inr rfl, he⟩
      have hdisj : Disjoint (blockUnion (T.take t)) (T[t]'htT).block := by
        rw [Finset.disjoint_left]
        intro e he hex
        unfold blockUnion at he
        rw [pc36_mem_foldr] at he
        obtain ⟨s, hs, hes⟩ := he
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
        have hxD := hsub t htT hex
        rw [Finset.mem_sdiff] at hxD
        by_cases hc : y.color = (T[t]'htT).color
        · exact hxD.2 (pc36_mem_blockSet (T.take t) _ y hy hc e hes)
        · have h1 := hcolsub y (List.mem_of_mem_take hy) hes
          exact Finset.disjoint_left.1 (hcol.1 _ _ hc) h1 hxD.1
      rw [htake, hU, Finset.card_union_of_disjoint hdisj, List.map_append, List.sum_append,
        ih (by omega)]
      simp
  have := key T.length le_rfl
  rw [List.take_length] at this
  rw [this]
  calc (blockUnion T).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

theorem solution {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (m : ℕ) (cols : ℕ → Fin k → Finset (Fin n)) (Ts : ℕ → List (Layer n k))
    (h0 : cols 0 = col ∧ Ts 0 = [])
    (hrun : ∀ i < m, Iter f h (cols i) (Ts i) (.next (cols (i + 1)) (Ts (i + 1)))) :
    m < 2 ^ n := by
  have inv : ∀ i ≤ m, IsValidColoring f S (cols i) ∧ IsValidSeq f h (cols i) (Ts i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨h0.1 ▸ hcol, ?_⟩
      intro t ht
      simp [h0.2] at ht
    | succ i ih =>
      intro hi
      obtain ⟨hc, hT⟩ := ih (by omega)
      obtain ⟨a, j, hpair, hs⟩ := hrun i (by omega)
      exact (pc312_step6 f hf hloop S h hh _ _ a j _ hs hc hT hpair).1 _ _ rfl
  let w : ℕ → List ℕ := fun i => (Ts i).map (fun x => x.block.card)
  have hpos : ∀ i ≤ m, ∀ b ∈ w i, 1 ≤ b := by
    intro i hi b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hx
    exact Finset.card_pos.2 ((inv i hi).2 t ht).2.2
  have hsum : ∀ i ≤ m, (w i).sum ≤ n := fun i hi =>
    pc313_sum_le f S h (cols i) (inv i hi).1 (Ts i) (inv i hi).2
  have hstep : ∀ i < m, pc313_phi n (w i) < pc313_phi n (w (i + 1)) := by
    intro i hi
    obtain ⟨hc, hT⟩ := inv i hi.le
    obtain ⟨a, j, hpair, hs⟩ := hrun i hi
    rcases pc313_step6_shape f hf hloop S h hh _ _ a j _ hs hc hT hpair _ _ rfl with
      ⟨R, -, he⟩ | ⟨t, ht, L, he, hlt⟩
    · simp only [w, he, List.map_append, List.map_singleton]
      exact pc313_phi_snoc _ _ n
    · simp only [w, he, List.map_append, List.map_singleton, List.map_take]
      exact pc313_phi_cut _ (hpos i hi.le) n t (by simpa [w] using ht) _ (hsum i hi.le)
        (by simpa [w] using hlt)
  have hge : ∀ i ≤ m, i ≤ pc313_phi n (w i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih => intro hi; have := ih (by omega); have := hstep i (by omega); omega
  have := pc313_phi_lt (w m) (hpos m le_rfl) n (hsum m le_rfl)
  have := hge m le_rfl
  omega
