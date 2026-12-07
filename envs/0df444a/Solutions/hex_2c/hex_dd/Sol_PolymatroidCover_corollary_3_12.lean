-- Prove2me | solution 1 for PolymatroidCover.corollary_3_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:06:44.006355+00:00
-- url     : https://prove2.me/submissions/838093d5-0580-4384-94c6-ff214ee87245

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

theorem solution {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (m : ℕ) (cols : ℕ → Fin k → Finset (Fin n)) (Ts : ℕ → List (Layer n k))
    (h0 : cols 0 = col ∧ Ts 0 = [])
    (hrun : ∀ i < m, Iter f h (cols i) (Ts i) (.next (cols (i + 1)) (Ts (i + 1))))
    (col' : Fin k → Finset (Fin n)) (hdone : Iter f h (cols m) (Ts m) (.done col')) :
    IsValidColoring f (insert h S) col' := by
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
  obtain ⟨hc, hT⟩ := inv m le_rfl
  obtain ⟨a, j, hpair, hs⟩ := hdone
  exact (pc312_step6 f hf hloop S h hh _ _ a j _ hs hc hT hpair).2 _ rfl
