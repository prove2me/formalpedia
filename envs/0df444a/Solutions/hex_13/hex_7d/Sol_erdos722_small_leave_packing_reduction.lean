-- Prove2me | solution 1 for erdos722_small_leave_packing_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T13:24:21.646844+00:00
-- url     : https://prove2.me/submissions/46865984-f3ea-4052-988c-8811bc9499b1

import Mathlib

open Filter Finset

theorem solution
    (htriple : ∀ᶠ n : ℕ in atTop, n % 6 = 1 ∨ n % 6 = 3 →
      ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 3) ∧ ∀ S : Finset (Fin n), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e)
    (hpack : ∀ r k : ℕ, 2 ≤ r → r < k → 4 ≤ k → ∀ᶠ n : ℕ in atTop,
      (∀ i < r, (k - i).choose (r - i) ∣ (n - i).choose (r - i)) →
      ∃ (P : Finset (Finset (Fin n))) (C : Finset (Finset (Finset (Fin n)))),
        (∀ e ∈ P, e.card = k) ∧
        (P : Set (Finset (Fin n))).PairwiseDisjoint (fun B ↦ B.powersetCard r) ∧
        (univ : Finset (Fin n)).powersetCard r \ P.biUnion (fun B ↦ B.powersetCard r) =
          C.biUnion id ∧
        (∀ L ∈ C, L.Nonempty ∧ L.card ≤ k.choose r) ∧
        (C : Set (Finset (Finset (Fin n)))).PairwiseDisjoint (fun L ↦ L.biUnion id)) :
    ∀ r k : ℕ, 1 ≤ r → r < k → ∀ᶠ n : ℕ in atTop,
      (∀ i < r, (k - i).choose (r - i) ∣ (n - i).choose (r - i)) →
        ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = k) ∧ ∀ S : Finset (Fin n), S.card = r → ∃! e, e ∈ H ∧ S ⊆ e := by
  have star_size : ∀ {n r : ℕ}, 1 ≤ r → ∀ (B : Finset (Fin n)) {x : Fin n},
      x ∈ B → ((B.powersetCard r).filter (fun A ↦ x ∈ A)).card = (B.card - 1).choose (r - 1) := by
    intro n r hr B x hx
    simpa only [singleton_subset_iff, card_singleton] using
      card_filter_powersetCard_subset {x} B r (singleton_subset_iff.mpr hx) (by simpa using hr)
  have leave_dvd : ∀ {n r k : ℕ}, 1 ≤ r →
      (k - 1).choose (r - 1) ∣ (n - 1).choose (r - 1) →
      ∀ {P : Finset (Finset (Fin n))}, (∀ e ∈ P, e.card = k) →
      (P : Set (Finset (Fin n))).PairwiseDisjoint (fun B ↦ B.powersetCard r) →
      ∀ (x : Fin n),
      (k - 1).choose (r - 1) ∣
        (((univ : Finset (Fin n)).powersetCard r \ P.biUnion (fun B ↦ B.powersetCard r)).filter
          (fun A ↦ x ∈ A)).card := by
    intro n r k hr hd P hu hp x
    let U := (univ : Finset (Fin n)).powersetCard r
    let D := P.biUnion (fun B ↦ B.powersetCard r)
    have hsub : D ⊆ U := by
      intro A hA
      obtain ⟨B, _, hB⟩ := mem_biUnion.mp hA
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hB).2⟩
    have heq : (U \ D).filter (fun A ↦ x ∈ A) =
        U.filter (fun A ↦ x ∈ A) \ D.filter (fun A ↦ x ∈ A) := by
      ext A; simp only [mem_filter, Finset.mem_sdiff]; tauto
    rw [heq, card_sdiff_of_subset (filter_subset_filter _ hsub)]
    apply Nat.dvd_sub
    · unfold U; rwa [star_size hr _ (mem_univ x), card_univ, Fintype.card_fin]
    · unfold D
      rw [filter_biUnion, card_biUnion]
      · apply Finset.dvd_sum
        intro B hB
        by_cases hx : x ∈ B
        · rw [star_size hr B hx, hu B hB]
        · have hz : (B.powersetCard r).filter (fun A ↦ x ∈ A) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro A hA
            obtain ⟨ha, hxA⟩ := mem_filter.mp hA
            exact hx ((mem_powersetCard.mp ha).1 hxA)
          rw [hz, card_empty]; exact dvd_zero _
      · intro B hB T hT hne
        exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hp hB hT hne)
  have small_component : ∀ {n r k : ℕ}, 2 ≤ r → r < k →
      ∀ {L : Finset (Finset (Fin n))}, L.Nonempty → L.card ≤ k.choose r →
      (∀ e ∈ L, e.card = r) →
      (∀ x ∈ L.biUnion id, (k - 1).choose (r - 1) ∣ (L.filter (fun A ↦ x ∈ A)).card) →
      (L.biUnion id).card = k ∧ (L.biUnion id).powersetCard r = L := by
    intro n r k hr hrk L hne hsize hu hd
    let S := L.biUnion id
    let d := (k - 1).choose (r - 1)
    have hdpos : 0 < d := Nat.choose_pos (by omega)
    have hdeg (x : Fin n) (hx : x ∈ S) : d ≤ (L.filter (fun A ↦ x ∈ A)).card := by
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      exact Nat.le_of_dvd (card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hxA⟩⟩) (hd x hx)
    have hsub : L ⊆ S.powersetCard r := by
      intro A hA
      exact mem_powersetCard.mpr ⟨fun _ hx ↦ mem_biUnion.mpr ⟨A, hA, hx⟩, hu A hA⟩
    have hcount : S.card * d ≤ L.card * r := by
      apply Finset.card_mul_le_card_mul (fun (x : Fin n) (A : Finset (Fin n)) ↦ x ∈ A) hdeg
      intro A hA
      rw [← hu A hA]
      exact card_le_card (fun _ hx ↦ (mem_filter.mp hx).2)
    have hid : k * d = k.choose r * r := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega),
        Nat.sub_add_cancel (show 1 ≤ r by omega), d] using
        Nat.add_one_mul_choose_eq (k - 1) (r - 1)
    have hle : S.card ≤ k := by
      apply Nat.le_of_mul_le_mul_right _ hdpos
      rw [hid]
      exact hcount.trans (Nat.mul_le_mul_right _ hsize)
    have hge : k ≤ S.card := by
      obtain ⟨A, hA⟩ := hne
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by rw [hu A hA]; omega)
      have hxs : x ∈ S := mem_biUnion.mpr ⟨A, hA, hx⟩
      have ht := (hdeg x hxs).trans (card_le_card (filter_subset_filter _ hsub))
      rw [star_size (show 1 ≤ r by omega) S hxs] at ht
      by_contra! hlt
      have hmono := Nat.choose_le_choose (r - 1) (show S.card - 1 ≤ k - 2 by omega)
      have heq : d = (k - 2).choose (r - 2) + (k - 2).choose (r - 1) := by
        simpa only [show k - 2 + 1 = k - 1 by omega, show r - 2 + 1 = r - 1 by omega, d]
          using Nat.choose_succ_succ' (k - 2) (r - 2)
      have : 0 < (k - 2).choose (r - 2) := Nat.choose_pos (by omega)
      omega
    have hcard := hle.antisymm hge
    refine ⟨hcard, (eq_of_subset_of_card_le hsub ?_).symm⟩
    rw [card_powersetCard, hcard]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
    rw [← hid, ← hcard]
    exact hcount
  intro r k hr hrk
  by_cases hr1 : r = 1
  · subst r
    filter_upwards with n hadm
    obtain ⟨q, rfl⟩ : k ∣ n := by simpa using hadm 0 one_pos
    have M (x : Fin (k * q)) j : x ∈ univ.image (fun t => finProdFinEquiv (t, j)) ↔ (finProdFinEquiv.symm x).2 = j := by
      simp only [mem_image, mem_univ, true_and]
      exact ⟨by rintro ⟨t, rfl⟩; simp, fun h => ⟨(finProdFinEquiv.symm x).1, by rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]⟩⟩
    refine ⟨univ.image fun j : Fin q => univ.image fun t : Fin k => finProdFinEquiv (t, j), fun b hb => ?_, fun S hS => ?_⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hb
      rw [card_image_of_injective _ fun a b h => by simpa using finProdFinEquiv.injective h]
      simp
    obtain ⟨x, rfl⟩ := card_eq_one.1 hS
    refine ⟨_, ⟨mem_image_of_mem _ (mem_univ (finProdFinEquiv.symm x).2), by simp [M]⟩, ?_⟩
    rintro _ ⟨hb, hs⟩
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    rw [singleton_subset_iff, M] at hs
    rw [hs]
  by_cases hk : 4 ≤ k
  · filter_upwards [hpack r k (by omega) hrk hk] with n hn hadm
    obtain ⟨P, C, hu, hp, hc, hs, hdis⟩ := hn hadm
    have hd := hadm 1 (by omega)
    let D := P.biUnion (fun B ↦ B.powersetCard r)
    have hL {L} (hl : L ∈ C) {A} (ha : A ∈ L) : A.card = r ∧ A ∉ D := by
      have hh : A ∈ C.biUnion id := mem_biUnion.mpr ⟨L, hl, ha⟩
      rw [← hc] at hh
      exact ⟨(mem_powersetCard.mp (Finset.mem_sdiff.mp hh).1).2, (Finset.mem_sdiff.mp hh).2⟩
    have heq {L M} (hl : L ∈ C) (hm : M ∈ C) {x} (hx : x ∈ L.biUnion id)
        (hy : x ∈ M.biUnion id) : L = M := by
      by_contra h
      exact disjoint_left.mp (hdis hl hm h) hx hy
    have hfull (L) (hl : L ∈ C) : (L.biUnion id).card = k ∧ (L.biUnion id).powersetCard r = L := by
      apply small_component (by omega) hrk (hs L hl).1 (hs L hl).2 (fun _ ha ↦ (hL hl ha).1)
      intro x hx
      have h := leave_dvd (show 1 ≤ r by omega) hd hu hp x
      rw [hc] at h
      have hstar : (C.biUnion id).filter (fun A ↦ x ∈ A) = L.filter (fun A ↦ x ∈ A) := by
        ext A
        simp only [mem_filter, mem_biUnion, id_eq]
        constructor
        · rintro ⟨⟨M, hm, ha⟩, hxa⟩
          have e : L = M := heq hl hm hx (mem_biUnion.mpr ⟨A, ha, hxa⟩)
          exact ⟨e.symm ▸ ha, hxa⟩
        · exact fun ⟨ha, hxa⟩ ↦ ⟨⟨L, hl, ha⟩, hxa⟩
      rwa [hstar] at h
    refine ⟨P ∪ C.image (fun L ↦ L.biUnion id), ?_, ?_⟩
    · intro B hb
      rcases mem_union.mp hb with h | h
      · exact hu B h
      · obtain ⟨L, hl, rfl⟩ := mem_image.mp h
        exact (hfull L hl).1
    intro A ha
    have hnew {B} (hb : B ∈ C.image (fun L ↦ L.biUnion id)) (hab : A ⊆ B) :
        ∃ L ∈ C, A ∈ L ∧ B = L.biUnion id := by
      obtain ⟨L, hl, rfl⟩ := mem_image.mp hb
      refine ⟨L, hl, ?_, rfl⟩
      rw [← (hfull L hl).2]
      exact mem_powersetCard.mpr ⟨hab, ha⟩
    by_cases h : A ∈ D
    · obtain ⟨B, hb, hab⟩ := mem_biUnion.mp h
      refine ⟨B, ⟨mem_union_left _ hb, (mem_powersetCard.mp hab).1⟩, ?_⟩
      rintro T ⟨ht, hat⟩
      rcases mem_union.mp ht with ht | ht
      · by_contra hne
        exact disjoint_left.mp (hp ht hb hne) (mem_powersetCard.mpr ⟨hat, ha⟩) hab
      · obtain ⟨L, hl, hal, _⟩ := hnew ht hat
        exact ((hL hl hal).2 h).elim
    · have hcA : A ∈ C.biUnion id := by
        rw [← hc]
        exact Finset.mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ha⟩, h⟩
      obtain ⟨L, hl, hal⟩ := mem_biUnion.mp hcA
      refine ⟨L.biUnion id, ⟨mem_union_right _ (mem_image_of_mem _ hl),
        fun _ hx ↦ mem_biUnion.mpr ⟨A, hal, hx⟩⟩, ?_⟩
      rintro T ⟨ht, hat⟩
      rcases mem_union.mp ht with ht | ht
      · exact (h (mem_biUnion.mpr ⟨T, ht, mem_powersetCard.mpr ⟨hat, ha⟩⟩)).elim
      · obtain ⟨M, hm, ham, rfl⟩ := hnew ht hat
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
        rw [heq hm hl (mem_biUnion.mpr ⟨A, ham, hx⟩) (mem_biUnion.mpr ⟨A, hal, hx⟩)]
  · have hr2 : r = 2 := by omega
    have hk3 : k = 3 := by omega
    subst r k
    filter_upwards [htriple, eventually_ge_atTop 1] with n ht hn hadm
    have h2 : 2 ∣ n - 1 := by simpa using hadm 1 (by decide)
    have h3 : 3 ∣ n.choose 2 := by
      have h := hadm 0 (by decide)
      simp only [Nat.sub_zero] at h
      exact h
    have heq : n * (n - 1) = n.choose 2 * 2 := by
      simpa only [Nat.sub_add_cancel hn, Nat.choose_one_right] using
        Nat.add_one_mul_choose_eq (n - 1) 1
    have hm : 3 ∣ n * (n - 1) := by rw [heq]; exact dvd_mul_of_dvd_left h3 2
    exact ht (by rcases Nat.prime_three.dvd_mul.mp hm with h | h <;> omega)
