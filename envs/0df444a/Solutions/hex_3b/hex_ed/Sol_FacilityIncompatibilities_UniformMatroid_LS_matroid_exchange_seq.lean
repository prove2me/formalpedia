-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.matroid_exchange_seq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:52:17.742233+00:00
-- url     : https://prove2.me/submissions/49fe1b5c-14a0-4d6f-afca-526f754ead16

import Mathlib
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS.MatroidAux
open Set
theorem dep_of_not {α : Type*} (M : Matroid α) (hE : M.E = Set.univ) {X : Set α}
    (h : ¬ M.Indep X) : M.Dep X := ⟨h, by rw [hE]; exact subset_univ _⟩
theorem sub_ground {α : Type*} (M : Matroid α) (hE : M.E = Set.univ) (X : Set α) : X ⊆ M.E := by
  rw [hE]; exact subset_univ _
theorem circ_transfer {α : Type*} (M : Matroid α) {I J : Set α} {e : α} (hI : M.Indep I)
    (hJ : M.Indep J) (heI : e ∉ I) (heJ : e ∉ J) (hecl : e ∈ M.closure I)
    (hsub : M.fundCircuit e I ⊆ insert e J) :
    e ∈ M.closure J ∧ ∀ x, (M.Indep (insert e J \ {x}) ↔ M.Indep (insert e I \ {x})) := by
  have hC := hI.fundCircuit_isCircuit hecl heI
  have heq := hC.eq_fundCircuit_of_subset hJ hsub
  have hecl' : e ∈ M.closure J := by
    have := hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e I)
    refine M.closure_subset_closure ?_ this
    intro a ha
    rcases hsub ha.1 with h | h
    · exact absurd h ha.2
    · exact h
  refine ⟨hecl', fun x => ?_⟩
  rw [← hJ.mem_fundCircuit_iff hecl' heJ, ← hI.mem_fundCircuit_iff hecl heI, ← heq]
theorem coe_ins_erase {α : Type*} [DecidableEq α] (J : Finset α) (a b : α) (hab : a ≠ b) :
    ((insert a (J.erase b) : Finset α) : Set α) = insert a (J : Set α) \ {b} := by
  ext x
  simp only [Finset.coe_insert, Finset.coe_erase, mem_insert_iff, mem_sdiff, Finset.mem_coe,
    mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨Or.inl rfl, hab⟩
    · exact ⟨Or.inr h1, h2⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
theorem image_range_succ {α : Type*} [DecidableEq α] (y : ℕ → α) (k : ℕ) :
    (Finset.range (k + 1)).image y = insert (y 0) ((Finset.range k).image fun s => y (s + 1)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases s with _ | s
    · exact Or.inl rfl
    · exact Or.inr ⟨s, by omega, rfl⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨s + 1, by omega, rfl⟩
theorem layer_cake {α : Type*} (A : Finset α) (w : α → ℤ) (W : ℤ) (hW : ∀ j ∈ A, w j ≤ W) :
    ∑ j ∈ A, max (w j) 0 = ∑ t ∈ Finset.Icc (1 : ℤ) W, ((A.filter fun j => t ≤ w j).card : ℤ) := by
  have : ∀ t ∈ Finset.Icc (1 : ℤ) W, ((A.filter fun j => t ≤ w j).card : ℤ) =
      ∑ j ∈ A, if t ≤ w j then (1 : ℤ) else 0 := by
    intro t _
    rw [Finset.card_filter]; push_cast; rfl
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfil : (Finset.Icc (1 : ℤ) W).filter (fun t => t ≤ w j) = Finset.Icc 1 (w j) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans (hW j hj)⟩, h3⟩
  rw [hfil, Int.card_Icc]
  simp only [add_sub_cancel_right]
  rw [Int.toNat_eq_max]
theorem card_le_of_subset_closure {α : Type*} (M : Matroid α) (A B : Finset α)
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) (hAB : (A : Set α) ⊆ M.closure B) :
    A.card ≤ B.card := by
  have h := hA.encard_le_eRk_of_subset hAB
  rw [Matroid.eRk_closure_eq, hB.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
    Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h
end FacilityIncompatibilities.UniformMatroid.LS.MatroidAux
namespace FacilityIncompatibilities.UniformMatroid.LS
open Set MatroidAux
theorem matroid_exchange_seq {α : Type*} [DecidableEq α] (M : Matroid α) (hE : M.E = Set.univ)
    (I : Finset α) (hI : M.Indep (I : Set α)) (k : ℕ) (y z : ℕ → α)
    (hy : ∀ s < k, y s ∈ I) (hz : ∀ s < k, z s ∉ I)
    (hyinj : ∀ s < k, ∀ t < k, y s = y t → s = t) (hzinj : ∀ s < k, ∀ t < k, z s = z t → s = t)
    (h1 : ∀ s < k, M.Indep (↑(insert (z s) (I.erase (y s))) : Set α))
    (h2 : ∀ s t, s < t → t < k → ¬ M.Indep (↑(insert (z t) (I.erase (y s))) : Set α)) :
    M.Indep (↑((I \ (Finset.range k).image y) ∪ (Finset.range k).image z) : Set α) ∧
    ((∀ s < k, ¬ M.Indep (↑(insert (z s) I) : Set α)) →
      M.closure (↑((I \ (Finset.range k).image y) ∪ (Finset.range k).image z) : Set α) =
        M.closure (I : Set α)) := by
  induction k generalizing I y z with
  | zero => simp [hI]
  | succ k ih =>
    have hy0 := hy 0 (by omega)
    have hz0 := hz 0 (by omega)
    have hyz : ∀ s < k + 1, ∀ t < k + 1, y s ≠ z t := by
      intro s hs t ht h; exact hz t ht (h ▸ hy s hs)
    set I1 := insert (z 0) (I.erase (y 0)) with hI1def
    have hI1 : M.Indep (I1 : Set α) := h1 0 (by omega)
    have hzI1 : ∀ t, 1 ≤ t → t < k + 1 → z t ∉ I1 := by
      intro t h1t ht hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · exact absurd (hzinj t ht 0 (by omega) h) (by omega)
      · exact hz t ht (Finset.mem_of_mem_erase h)
    have key : ∀ t, 1 ≤ t → t < k + 1 → z t ∈ M.closure (I1 : Set α) ∧
        ∀ x, (M.Indep (insert (z t) (I1 : Set α) \ {x}) ↔
          M.Indep (insert (z t) (I : Set α) \ {x})) := by
      intro t h1t ht
      have hzt : z t ∉ (I : Set α) := hz t ht
      have hn := h2 0 t (by omega) ht
      rw [coe_ins_erase I _ _ (hyz 0 (by omega) t ht).symm] at hn
      have hdep : ¬ M.Indep (insert (z t) (I : Set α)) := fun h => hn (h.subset sdiff_subset)
      have hcl : z t ∈ M.closure (I : Set α) :=
        (hI.mem_closure_iff_of_notMem hzt).2 (dep_of_not M hE hdep)
      have hy0C : y 0 ∉ M.fundCircuit (z t) (I : Set α) := by
        rw [hI.mem_fundCircuit_iff hcl hzt]; exact hn
      refine circ_transfer M hI hI1 hzt (by simpa using hzI1 t h1t ht) hcl ?_
      intro a ha
      rcases (M.fundCircuit_subset_insert (z t) (I : Set α)) ha with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        have hne : a ≠ y 0 := fun h' => hy0C (h' ▸ ha)
        simp only [hI1def, Finset.coe_insert, Finset.coe_erase, mem_insert_iff, mem_sdiff,
          mem_singleton_iff]
        exact Or.inr ⟨h, hne⟩
    obtain ⟨ihI, ihC⟩ := ih I1 hI1 (fun s => y (s + 1)) (fun s => z (s + 1))
      (fun s hs => by
        refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => ?_, hy _ (by omega)⟩)
        exact absurd (hyinj _ (by omega) 0 (by omega) h) (by omega))
      (fun s hs => hzI1 (s + 1) (by omega) (by omega))
      (fun s hs t ht h => by have := hyinj _ (by omega) _ (by omega) h; omega)
      (fun s hs t ht h => by have := hzinj _ (by omega) _ (by omega) h; omega)
      (fun s hs => by
        have hk := (key (s + 1) (by omega) (by omega)).2 (y (s + 1))
        have hne := (hyz (s + 1) (by omega) (s + 1) (by omega)).symm
        rw [coe_ins_erase I1 _ _ hne, hk, ← coe_ins_erase I _ _ hne]
        exact h1 (s + 1) (by omega))
      (fun s t hst ht => by
        have hk := (key (t + 1) (by omega) (by omega)).2 (y (s + 1))
        have hne := (hyz (s + 1) (by omega) (t + 1) (by omega)).symm
        rw [coe_ins_erase I1 _ _ hne, hk, ← coe_ins_erase I _ _ hne]
        exact h2 (s + 1) (t + 1) (by omega) (by omega))
    have hset : (I1 \ (Finset.range k).image (fun s => y (s + 1))) ∪
        (Finset.range k).image (fun s => z (s + 1)) =
        (I \ (Finset.range (k + 1)).image y) ∪ (Finset.range (k + 1)).image z := by
      rw [image_range_succ y, image_range_succ z]
      have hz0Y : z 0 ∉ (Finset.range k).image (fun s => y (s + 1)) := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro s hs h; exact hyz (s + 1) (by omega) 0 (by omega) h
      ext x
      simp only [hI1def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (⟨(rfl | ⟨hx1, hx2⟩), hx3⟩ | hx)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨hx2, fun h => h.elim hx1 hx3⟩
        · exact Or.inr (Or.inr hx)
      · rintro (⟨hx1, hx2⟩ | (rfl | hx))
        · exact Or.inl ⟨Or.inr ⟨fun h => hx2 (Or.inl h), hx1⟩, fun h => hx2 (Or.inr h)⟩
        · exact Or.inl ⟨Or.inl rfl, hz0Y⟩
        · exact Or.inr hx
    rw [← hset]
    refine ⟨ihI, fun hdepall => ?_⟩
    rw [ihC (fun s hs h => by
      have hcl := (key (s + 1) (by omega) (by omega)).1
      have := (hI1.insert_indep_iff_of_notMem (by simpa using hzI1 (s + 1) (by omega) (by omega))).1
        (by simpa using h)
      exact this.2 hcl)]
    have hz0cl : z 0 ∈ M.closure (I : Set α) :=
      (hI.mem_closure_iff_of_notMem hz0).2 (dep_of_not M hE (by simpa using hdepall 0 (by omega)))
    have hy0I1 : y 0 ∉ (I1 : Set α) := by
      intro h
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 h) with h | h
      · exact hyz 0 (by omega) 0 (by omega) h
      · simp at h
    have hy0cl : y 0 ∈ M.closure (I1 : Set α) := by
      refine (hI1.mem_closure_iff_of_notMem hy0I1).2 (dep_of_not M hE fun h => ?_)
      apply hdepall 0 (by omega)
      refine h.subset ?_
      intro a ha
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at ha
      simp only [hI1def, Finset.coe_insert, Finset.coe_erase, mem_insert_iff, mem_sdiff,
        mem_singleton_iff, Finset.mem_coe]
      by_cases hay : a = y 0
      · exact Or.inl hay
      · rcases ha with rfl | ha
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨ha, hay⟩)
    apply subset_antisymm
    · apply M.closure_subset_closure_of_subset_closure
      intro a ha
      simp only [hI1def, Finset.coe_insert, Finset.coe_erase, mem_insert_iff, mem_sdiff,
        mem_singleton_iff, Finset.mem_coe] at ha
      rcases ha with rfl | ⟨ha, _⟩
      · exact hz0cl
      · exact M.subset_closure _ (sub_ground M hE _) ha
    · apply M.closure_subset_closure_of_subset_closure
      intro a ha
      by_cases hay : a = y 0
      · rw [hay]; exact hy0cl
      · apply M.subset_closure _ (sub_ground M hE _)
        simp only [hI1def, Finset.coe_insert, Finset.coe_erase, mem_insert_iff, mem_sdiff,
          mem_singleton_iff, Finset.mem_coe]
        exact Or.inr ⟨ha, hay⟩
theorem matroid_local_max {α : Type*} [DecidableEq α] (M : Matroid α) (hE : M.E = Set.univ)
    (G F : Finset α) (hFG : F ⊆ G) (hF : M.Indep (F : Set α)) (w : α → ℤ)
    (h1 : ∀ y ∈ F, 0 ≤ w y)
    (h2 : ∀ x ∈ G, x ∉ F → M.Indep (↑(insert x F) : Set α) → w x ≤ 0)
    (h3 : ∀ x ∈ G, x ∉ F → ∀ y ∈ F, M.Indep (↑(insert x (F.erase y)) : Set α) → w x ≤ w y) :
    ∀ T ⊆ G, M.Indep (T : Set α) → ∑ j ∈ T, w j ≤ ∑ j ∈ F, w j := by
  intro T hTG hT
  have hspan : ∀ t : ℤ, 1 ≤ t → ∀ x ∈ G, t ≤ w x →
      x ∈ M.closure ((F.filter fun j => t ≤ w j : Finset α) : Set α) := by
    intro t ht x hxG hxt
    by_cases hxF : x ∈ F
    · exact M.subset_closure _ (sub_ground M hE _) (by simp [hxF, hxt])
    have hxF' : x ∉ (F : Set α) := by simpa using hxF
    have hdep : ¬ M.Indep (insert x (F : Set α)) := fun h =>
      absurd (h2 x hxG hxF (by simpa using h)) (by omega)
    have hcl : x ∈ M.closure (F : Set α) :=
      (hF.mem_closure_iff_of_notMem hxF').2 (dep_of_not M hE hdep)
    have hC := hF.fundCircuit_isCircuit hcl hxF'
    refine M.closure_subset_closure ?_ (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x _))
    intro yy hyy
    have hyF : yy ∈ F := by
      rcases M.fundCircuit_subset_insert x (F : Set α) hyy.1 with h | h
      · exact absurd h hyy.2
      · exact h
    have hind := (hF.mem_fundCircuit_iff hcl hxF').1 hyy.1
    have hne : x ≠ yy := fun h => hyy.2 h.symm
    rw [← coe_ins_erase F x yy hne] at hind
    have := h3 x hxG hxF yy hyF hind
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hyF, hxt.trans this⟩
  have hcard : ∀ t : ℤ, 1 ≤ t → (T.filter fun j => t ≤ w j).card ≤ (F.filter fun j => t ≤ w j).card := by
    intro t ht
    apply card_le_of_subset_closure M _ _
      (hT.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
      (hF.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
    exact hspan t ht x (hTG hx.1) hx.2
  set W : ℤ := ∑ j ∈ G, |w j|
  have hWj : ∀ j ∈ G, w j ≤ W := fun j hj =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |w j|) (fun _ _ => abs_nonneg _) hj)
  calc ∑ j ∈ T, w j ≤ ∑ j ∈ T, max (w j) 0 := Finset.sum_le_sum fun j _ => le_max_left _ _
    _ = ∑ t ∈ Finset.Icc (1 : ℤ) W, ((T.filter fun j => t ≤ w j).card : ℤ) :=
        layer_cake T w W fun j hj => hWj j (hTG hj)
    _ ≤ ∑ t ∈ Finset.Icc (1 : ℤ) W, ((F.filter fun j => t ≤ w j).card : ℤ) :=
        Finset.sum_le_sum fun t ht => by
          have := hcard t (Finset.mem_Icc.1 ht).1
          exact_mod_cast this
    _ = ∑ j ∈ F, max (w j) 0 := (layer_cake F w W fun j hj => hWj j (hFG hj)).symm
    _ = ∑ j ∈ F, w j := Finset.sum_congr rfl fun j hj => max_eq_left (h1 j hj)
end FacilityIncompatibilities.UniformMatroid.LS
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution {α : Type*} [DecidableEq α] (M : Matroid α) (hE : M.E = Set.univ)
    (I : Finset α) (hI : M.Indep (I : Set α)) (k : ℕ) (y z : ℕ → α)
    (hy : ∀ s < k, y s ∈ I) (hz : ∀ s < k, z s ∉ I)
    (hyinj : ∀ s < k, ∀ t < k, y s = y t → s = t) (hzinj : ∀ s < k, ∀ t < k, z s = z t → s = t)
    (h1 : ∀ s < k, M.Indep (↑(insert (z s) (I.erase (y s))) : Set α))
    (h2 : ∀ s t, s < t → t < k → ¬ M.Indep (↑(insert (z t) (I.erase (y s))) : Set α)) :
    M.Indep (↑((I \ (Finset.range k).image y) ∪ (Finset.range k).image z) : Set α) ∧
    ((∀ s < k, ¬ M.Indep (↑(insert (z s) I) : Set α)) →
      M.closure (↑((I \ (Finset.range k).image y) ∪ (Finset.range k).image z) : Set α) =
        M.closure (I : Set α)) := by
  apply FacilityIncompatibilities.UniformMatroid.LS.matroid_exchange_seq <;> assumption
