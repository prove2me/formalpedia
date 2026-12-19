-- Prove2me | solution 1 for LipStableCA.observation_4_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:59.067513+00:00
-- url     : https://prove2.me/submissions/8a63c848-40af-4883-81cb-16d55f9bdc6b

import Definitions.hex_64.hex_42.Def_LipStableCA_discountIndex

open LipStableCA

private theorem first_spec {α : Type*} (ord : LinearOrder α) (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : firstMaximizerOn ord s hs f ∈ s ∧
    (∀ b ∈ s, f b ≤ f (firstMaximizerOn ord s hs f)) ∧
    (∀ b ∈ s, (∀ c ∈ s, f c ≤ f b) → ord.le (firstMaximizerOn ord s hs f) b) := by
  classical
  letI := ord
  let D := s.filter fun a => ∀ b ∈ s, f b ≤ f a
  have hd : D.Nonempty := by
    obtain ⟨a,ha,hh⟩ := Finset.exists_max_image s f hs
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩⟩
  have hx := Finset.mem_filter.mp (D.min'_mem hd)
  refine ⟨hx.1,hx.2,?_⟩
  intro b hb hh
  exact D.min'_le b (Finset.mem_filter.mpr ⟨hb,hh⟩)

private theorem sel_opt {n m : ℕ} (ord : LinearOrder (Alloc n m)) (a : Fin n → Finset (Fin m) → ℝ)
    (u : Profile n m) : (∀ T, discountedWelfare a u T ≤ discountedWelfare a u (selected ord a u)) ∧
    ∀ T, (∀ T', discountedWelfare a u T' ≤ discountedWelfare a u T) → ord.le (selected ord a u) T := by
  have h := first_spec ord Finset.univ Finset.univ_nonempty (discountedWelfare a u)
  exact ⟨fun T => h.2.1 T (Finset.mem_univ _),fun T ht => h.2.2 T (Finset.mem_univ _) (fun U _ => ht U)⟩

private theorem disc_split {n m : ℕ} (a : Fin n → Finset (Fin m) → ℝ) (u : Profile n m)
    (T : Alloc n m) (i : Fin n) :
    discountedWelfare a u T = othersDiscounted a u i T + a i (T.1 i) * u i (T.1 i) := by
  unfold discountedWelfare othersDiscounted
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

private theorem disc_rest {n m : ℕ} (a : Fin n → Finset (Fin m) → ℝ) {u v : Profile n m}
    (i : Fin n) (he : ∀ j, j ≠ i → u j = v j) : othersDiscounted a u i = othersDiscounted a v i := by
  funext T
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j (Finset.mem_erase.mp hj).1]

private theorem idx_valid {n m : ℕ} (i : Fin n) (𝓑 : Finset (Finset (Fin m))) (T : Alloc n m) :
    IsIndex 𝓑 (allocIndex i 𝓑 T) := by
  intro B h
  unfold allocIndex at h
  split at h
  · next he => rwa [← Option.some.inj h]
  · contradiction

private theorem idx_max {n m : ℕ} (a : Fin n → Finset (Fin m) → ℝ) (i : Fin n) (v : Profile n m)
    (𝓑 : Finset (Finset (Fin m))) {u : Profile n m} (hu : InPattern v i 𝓑 u) :
    (∀ T, discountedWelfare a u T ≤ score a v i 𝓑 u (allocIndex i 𝓑 T)) ∧
    (∀ T, discountedWelfare a u T = score a v i 𝓑 u (allocIndex i 𝓑 T) ↔
      Attains a v i 𝓑 T (allocIndex i 𝓑 T)) ∧
    (∀ k, IsIndex 𝓑 k → ∃ T, allocIndex i 𝓑 T = k ∧ discountedWelfare a u T = score a v i 𝓑 u k) := by
  classical
  have hn : ∅ ∉ 𝓑 := by
    rw [← hu.2.2, (hu.1 i).1]
    exact lt_irrefl _
  have h0 : ∀ B, B ∉ 𝓑 → u i B = 0 := by
    intro B hB
    have h := (hu.1 i).2 ∅ B (Finset.empty_subset _)
    rw [(hu.1 i).1] at h
    exact le_antisymm (not_lt.mp (fun ht => hB ((hu.2.2 B).mp ht))) h
  have hr : ∀ T, discountedWelfare a u T = othersDiscounted a v i T + a i (T.1 i) * u i (T.1 i) := by
    intro T; rw [disc_split a u T i,disc_rest a i hu.2.1]
  have hB : ∀ B, ∃ T : Alloc n m, T.1 i = B ∧ othersDiscounted a v i T = cBundle a v i B := by
    intro B
    let D := Finset.univ.filter fun T : Alloc n m => T.1 i = B
    have hD : D.Nonempty := ⟨Alloc.single i B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change (if i = i then B else ∅) = B
      simp⟩⟩
    obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image D (othersDiscounted a v i) hD
    exact ⟨T,(Finset.mem_filter.mp hT).2,le_antisymm (Finset.le_sup' (othersDiscounted a v i) hT)
      (by unfold cBundle; apply Finset.sup'_le; exact hmax)⟩
  refine ⟨?_,?_,?_⟩
  · intro T
    have ht : othersDiscounted a v i T ≤ cBundle a v i (T.1 i) := by
      unfold cBundle
      apply Finset.le_sup' (othersDiscounted a v i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    rw [hr,allocIndex]
    split
    · exact add_le_add_left ht _
    · next h =>
        rw [h0 _ h,mul_zero,add_zero,score]
        apply ht.trans
        unfold cZero
        apply Finset.le_sup' (cBundle a v i)
        exact Finset.mem_insert_of_mem (Finset.mem_compl.mpr h)
  · intro T
    rw [hr,Attains,allocIndex]
    split
    · simp only [score, cIndex, add_left_inj]
    · next h => simp [score,cIndex,h0 _ h]
  · intro k hk
    cases k with
    | some B =>
      obtain ⟨T,hT,hmax⟩ := hB B
      refine ⟨T,by simp [allocIndex,hT,hk B rfl], ?_⟩
      rw [hr,hmax,hT,score]
    | none =>
      let D := insert (∅ : Finset (Fin m)) 𝓑ᶜ
      obtain ⟨B,hB',hmax⟩ := Finset.exists_max_image D (cBundle a v i) ⟨∅,Finset.mem_insert_self _ _⟩
      have hb : B ∉ 𝓑 := by
        rcases Finset.mem_insert.mp hB' with rfl|h
        · exact hn
        · exact Finset.mem_compl.mp h
      have he : cBundle a v i B = cZero a v i 𝓑 := le_antisymm (Finset.le_sup' (cBundle a v i) hB')
        (by unfold cZero; apply Finset.sup'_le; exact hmax)
      obtain ⟨T,hT,hatt⟩ := hB B
      refine ⟨T,by simp [allocIndex,hT,hb],?_⟩
      rw [hr,hatt,hT,h0 _ hb,mul_zero,add_zero,he,score]

private theorem idx_criterion {n m : ℕ} (a : Fin n → Finset (Fin m) → ℝ) (i : Fin n) (v : Profile n m)
    (𝓑 : Finset (Finset (Fin m))) {u : Profile n m} (hu : InPattern v i 𝓑 u) (T : Alloc n m) :
    (∀ T', discountedWelfare a u T' ≤ discountedWelfare a u T) ↔
      (∀ k, IsIndex 𝓑 k → score a v i 𝓑 u k ≤ score a v i 𝓑 u (allocIndex i 𝓑 T)) ∧
      Attains a v i 𝓑 T (allocIndex i 𝓑 T) := by
  obtain ⟨hb,he,hw⟩ := idx_max a i v 𝓑 hu
  constructor
  · intro h
    have hg : ∀ k, IsIndex 𝓑 k → score a v i 𝓑 u k ≤ discountedWelfare a u T := by
      intro k hk
      obtain ⟨X,_,hx⟩ := hw k hk
      rw [← hx]; exact h X
    exact ⟨fun k hk => (hg k hk).trans (hb T), (he T).mp (le_antisymm (hb T) (hg _ (idx_valid _ _ _)))⟩
  · rintro ⟨h,ht⟩ T'
    rw [(he T).mpr ht]
    exact (hb T').trans (h _ (idx_valid _ _ _))

theorem solution {n m : ℕ} (ord : LinearOrder (Alloc n m)) (i : Fin n) (v : Profile n m)
    (𝓑 : Finset (Finset (Fin m))) (a : Fin n → Finset (Fin m) → ℝ) (u : Profile n m)
    (hu : InPattern v i 𝓑 u) :
    (∀ T : Alloc n m, (∀ T', discountedWelfare a u T' ≤ discountedWelfare a u T) ↔
      (∀ k, IsIndex 𝓑 k → score a v i 𝓑 u k ≤ score a v i 𝓑 u (allocIndex i 𝓑 T)) ∧
        Attains a v i 𝓑 T (allocIndex i 𝓑 T)) ∧
    (∀ k, IsIndex 𝓑 k → score a v i 𝓑 u k ≤ score a v i 𝓑 u (selectedIndex ord i 𝓑 a u)) ∧
    (∀ j, IsIndex 𝓑 j → (∀ k, IsIndex 𝓑 k → k ≠ j → score a v i 𝓑 u k < score a v i 𝓑 u j) →
      selectedIndex ord i 𝓑 a u = j) ∧
    (Attains a v i 𝓑 (selected ord a u) (selectedIndex ord i 𝓑 a u) ∧
      ∀ T : Alloc n m, allocIndex i 𝓑 T = selectedIndex ord i 𝓑 a u →
        Attains a v i 𝓑 T (selectedIndex ord i 𝓑 a u) → ord.le (selected ord a u) T) ∧
    (∀ u' : Profile n m, InPattern v i 𝓑 u' →
      selectedIndex ord i 𝓑 a u = selectedIndex ord i 𝓑 a u' → selected ord a u = selected ord a u') := by
  letI := ord
  have hbest : ∀ w, InPattern v i 𝓑 w →
      (∀ k, IsIndex 𝓑 k → score a v i 𝓑 w k ≤ score a v i 𝓑 w (selectedIndex ord i 𝓑 a w)) ∧
      Attains a v i 𝓑 (selected ord a w) (selectedIndex ord i 𝓑 a w) :=
    fun w hw => (idx_criterion a i v 𝓑 hw _).mp (sel_opt ord a w).1
  have hmin : ∀ w, InPattern v i 𝓑 w → ∀ T, allocIndex i 𝓑 T = selectedIndex ord i 𝓑 a w →
      Attains a v i 𝓑 T (selectedIndex ord i 𝓑 a w) → ord.le (selected ord a w) T := by
    intro w hw T he ht
    apply (sel_opt ord a w).2
    apply (idx_criterion a i v 𝓑 hw _).mpr
    rw [he]
    exact ⟨(hbest w hw).1,ht⟩
  refine ⟨idx_criterion a i v 𝓑 hu,(hbest u hu).1,?_,⟨(hbest u hu).2,hmin u hu⟩,?_⟩
  · intro j hj hstrict
    by_contra hne
    exact not_lt_of_ge ((hbest u hu).1 _ hj) (hstrict _ (idx_valid _ _ _) hne)
  · intro w hw he
    apply le_antisymm
    · apply hmin u hu _ he.symm
      rw [he]
      exact (hbest w hw).2
    · apply hmin w hw _ he
      rw [← he]
      exact (hbest u hu).2
