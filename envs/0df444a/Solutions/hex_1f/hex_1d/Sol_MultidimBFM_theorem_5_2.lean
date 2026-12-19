-- Prove2me | solution 1 for MultidimBFM.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:30:46.171267+00:00
-- url     : https://prove2.me/submissions/e1462894-ebca-40f2-8bd8-6b095d709e02

import Mathlib
import Definitions.hex_a2.hex_fb.Def_MultidimBFM_SecondOpt

open MultidimBFM Finset

theorem T52_le_optI {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (i : Fin k) (S : Finset (Fin n)) (hS : S ⊆ G owner i)
    (hcost : totalCost owner c S ≤ B) : v S ≤ optI owner v B c i := by
  have hmem : S ∈ (G owner i).powerset.filter (fun S => totalCost owner c S ≤ B) := by
    rw [mem_filter, mem_powerset]; exact ⟨hS, hcost⟩
  unfold optI fmax
  rw [dif_pos ⟨S, hmem⟩]
  exact le_sup' v hmem

theorem T52_disj {n k : ℕ} (owner : Fin n → Fin k) (S : Finset (Fin n)) (a l : Fin k)
    (hS : S ⊆ G owner a) (h : a ≠ l) : S ∩ G owner l = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hne
  rw [mem_inter] at he
  have h1 := hS he.1
  have h2 := he.2
  simp only [G, mem_filter, mem_univ, true_and] at h1 h2
  exact h (h1.symm.trans h2)

theorem T52_totalCost_sub {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (c : Profile n k) (hc : InClass C c) (j : Fin k)
    (S : Finset (Fin n)) (hS : S ⊆ G owner j) : totalCost owner c S = c j S := by
  unfold totalCost
  rw [sum_eq_single j]
  · rw [inter_eq_left.mpr hS]
  · intro l _ hl
    rw [T52_disj owner S j l hS (Ne.symm hl)]
    exact (hC l (c l) (hc l)).2.1
  · intro h; exact absurd (mem_univ j) h

theorem T52_totalCost_empty {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (c : Profile n k) (hc : InClass C c) :
    totalCost owner c ∅ = 0 := by
  unfold totalCost
  apply sum_eq_zero
  intro l _
  rw [empty_inter]
  exact (hC l (c l) (hc l)).2.1

theorem T52_inClass_update {n k : ℕ} (C : Fin k → Set (CostFn n)) (c : Profile n k)
    (hc : InClass C c) (i : Fin k) (ci' : CostFn n) (hci' : ci' ∈ C i) :
    InClass C (Function.update c i ci') := by
  intro l
  by_cases h : l = i
  · subst h; simpa using hci'
  · rw [Function.update_of_ne h]; exact hc l

theorem T52_optI_update {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (B : ℝ) (c : Profile n k)
    (hc : InClass C c) (i : Fin k) (ci' : CostFn n) (hci' : ci' ∈ C i) (j : Fin k)
    (hji : j ≠ i) :
    optI owner v B (Function.update c i ci') j = optI owner v B c j := by
  unfold optI
  congr 1
  apply filter_congr
  intro S hS
  rw [mem_powerset] at hS
  rw [T52_totalCost_sub owner C hC _ (T52_inClass_update C c hc i ci' hci') j S hS,
    T52_totalCost_sub owner C hC c hc j S hS, Function.update_of_ne hji]

theorem T52_fam_update {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (B : ℝ) (c : Profile n k)
    (hc : InClass C c) (i : Fin k) (ci' : CostFn n) (hci' : ci' ∈ C i) (S : Finset (Fin n)) :
    InSecondOptFamily owner v B (Function.update c i ci') i S ↔
      InSecondOptFamily owner v B c i S := by
  have h : ∀ j, j ≠ i → optI owner v B (Function.update c i ci') j = optI owner v B c j :=
    fun j hj => T52_optI_update owner C hC v B c hc i ci' hci' j hj
  unfold InSecondOptFamily
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j hj => ?_, fun j hj => ?_⟩
    · rw [← h j hj.ne]; exact h2 j hj
    · rw [← h j hj.ne']; exact h3 j hj
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j hj => ?_, fun j hj => ?_⟩
    · rw [h j hj.ne]; exact h2 j hj
    · rw [h j hj.ne']; exact h3 j hj

theorem T52_unique {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (a b : Fin k) (S T : Finset (Fin n))
    (hS : InSecondOptFamily owner v B c a S) (hT : InSecondOptFamily owner v B c b T)
    (hSc : totalCost owner c S ≤ B) (hTc : totalCost owner c T ≤ B) : a = b := by
  have ha := T52_le_optI owner v B c a S hS.1 hSc
  have hb := T52_le_optI owner v B c b T hT.1 hTc
  rcases lt_trichotomy a b with h | h | h
  · have h1 := hS.2.2 b h
    have h2 := hT.2.1 a h
    linarith
  · exact h
  · have h1 := hS.2.1 b h
    have h2 := hT.2.2 a h
    linarith

theorem T52_lemma51 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (c : Profile n k) (hc : InClass C c) :
    ∃ i S, InSecondOptFamily owner v B c i S ∧ totalCost owner c S ≤ B := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  obtain ⟨m, -, hm⟩ := exists_max_image univ (optI owner v B c) hne
  have hM : (univ.filter (fun j => ∀ l, optI owner v B c l ≤ optI owner v B c j)).Nonempty :=
    ⟨m, mem_filter.mpr ⟨mem_univ _, fun l => hm l (mem_univ l)⟩⟩
  obtain ⟨i, hiM, himax⟩ : ∃ i ∈ univ.filter (fun j => ∀ l, optI owner v B c l ≤ optI owner v B c j),
      ∀ l ∈ univ.filter (fun j => ∀ l, optI owner v B c l ≤ optI owner v B c j), l ≤ i :=
    ⟨_, max'_mem _ hM, fun l hl => le_max' _ l hl⟩
  have hi1 : ∀ l, optI owner v B c l ≤ optI owner v B c i := (mem_filter.mp hiM).2
  have hi2 : ∀ l, i < l → optI owner v B c l < optI owner v B c i := by
    intro l hl
    by_contra hcon
    rw [not_lt] at hcon
    have hlM : l ∈ univ.filter (fun j => ∀ l, optI owner v B c l ≤ optI owner v B c j) :=
      mem_filter.mpr ⟨mem_univ l, fun l' => (hi1 l').trans hcon⟩
    exact absurd (himax l hlM) (not_le.mpr hl)
  have hmem0 : (∅ : Finset (Fin n)) ∈
      (G owner i).powerset.filter (fun S => totalCost owner c S ≤ B) := by
    rw [mem_filter, mem_powerset]
    exact ⟨empty_subset _, by rw [T52_totalCost_empty owner C hC c hc]; exact hB⟩
  obtain ⟨S, hS, hSv⟩ := exists_mem_eq_sup' ⟨∅, hmem0⟩ v
  have hfi : optI owner v B c i = v S := by
    unfold optI fmax; rw [dif_pos ⟨∅, hmem0⟩]; exact hSv
  rw [mem_filter, mem_powerset] at hS
  refine ⟨i, S, ⟨hS.1, fun j _ => ?_, fun j hj => ?_⟩, hS.2⟩
  · rw [← hfi]; exact hi1 j
  · rw [← hfi]; exact hi2 j hj

theorem solution {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℝ)
    (hB : 0 ≤ B) (sel : Profile n k → Fin k × Finset (Fin n))
    (hsel : IsSecondOptSel owner C v B sel) :
    (secondOpt B sel).IsBF owner C B ∧
      ∀ c, InClass C c → (sel c).2 ⊆ G owner (sel c).1 ∧
        (∀ i, i ≠ (sel c).1 → optI owner v B c i ≤ v (sel c).2) ∧
        (∀ i, i ≠ (sel c).1 → ∀ S, S ⊆ G owner i → totalCost owner c S ≤ B → v S ≤ v (sel c).2) := by
  have hbudget : ∀ c, InClass C c → totalCost owner c (sel c).2 ≤ B := by
    intro c hc
    obtain ⟨i, S, hS, hSc⟩ := T52_lemma51 hk owner C hC v B hB c hc
    exact ((hsel c hc).2.1 i S hS).trans hSc
  have hutil : ∀ (i : Fin k) (ci : CostFn n) (e : Profile n k),
      (secondOpt B sel).utility owner i ci e =
        (if i = (sel e).1 ∧ (sel e).2 ≠ ∅ then B else 0) - ci ((sel e).2 ∩ G owner i) :=
    fun _ _ _ => rfl
  have hIR : (secondOpt B sel).IsIR owner C := by
    intro c hc i
    rw [hutil]
    obtain ⟨hfam, -, -⟩ := hsel c hc
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      rw [inter_eq_left.mpr hfam.1, ← T52_totalCost_sub owner C hC c hc _ _ hfam.1]
      linarith [hbudget c hc]
    · by_cases hi : i = (sel c).1
      · have h0 : (sel c).2 = ∅ := by
          by_contra hS; exact h ⟨hi, hS⟩
        rw [h0, empty_inter, (hC i (c i) (hc i)).2.1]; simp
      · rw [T52_disj owner _ _ _ hfam.1 (Ne.symm hi), (hC i (c i) (hc i)).2.1]; simp
  have hNPT : (secondOpt B sel).IsNPT owner C := by
    intro c hc i h
    show (if i = (sel c).1 ∧ (sel c).2 ≠ ∅ then B else 0) = 0
    rw [if_neg]
    rintro ⟨rfl, hne⟩
    change (sel c).2 ∩ G owner (sel c).1 = ∅ at h
    rw [inter_eq_left.mpr (hsel c hc).1.1] at h
    exact hne h
  have hBud : ∀ c, InClass C c → ∑ i, (secondOpt B sel).pay c i ≤ B := by
    intro c _
    show ∑ i, (if i = (sel c).1 ∧ (sel c).2 ≠ ∅ then B else 0) ≤ B
    by_cases hS : (sel c).2 = ∅
    · simp [hS, hB]
    · simp [hS]
  have hTruth : (secondOpt B sel).IsTruthful owner C := by
    intro c hc i ci' hci'
    have hdc := T52_inClass_update C c hc i ci' hci'
    have hIRc := hIR c hc i
    have hnn : ∀ X, 0 ≤ c i X := fun X => by
      have h := hC i (c i) (hc i)
      rw [← h.2.1]; exact h.2.2 ∅ X (empty_subset X)
    rw [hutil]
    split_ifs with h
    swap
    · linarith [hnn ((sel (Function.update c i ci')).2 ∩ G owner i)]
    obtain ⟨hid, hned⟩ := h
    obtain ⟨hfamd, -, hempd⟩ := hsel _ hdc
    rw [← hid] at hfamd
    have hfamc : InSecondOptFamily owner v B c i (sel (Function.update c i ci')).2 :=
      (T52_fam_update owner C hC v B c hc i ci' hci' _).mp hfamd
    rw [inter_eq_left.mpr hfamc.1]
    by_cases hbig : B < c i (sel (Function.update c i ci')).2
    · linarith
    rw [not_lt] at hbig
    have htd : totalCost owner c (sel (Function.update c i ci')).2 ≤ B := by
      rw [T52_totalCost_sub owner C hC c hc i _ hfamc.1]; exact hbig
    obtain ⟨hfamc', hminc, -⟩ := hsel c hc
    have hle := hminc i _ hfamc
    have hic : (sel c).1 = i := T52_unique owner v B c _ _ _ _ hfamc' hfamc (hle.trans htd) htd
    have hnec : (sel c).2 ≠ ∅ := by
      intro h0
      apply hned
      apply hempd
      refine ⟨i, (T52_fam_update owner C hC v B c hc i ci' hci' _).mpr ?_⟩
      have := hfamc'
      rw [h0, hic] at this
      exact this
    rw [hutil, if_pos ⟨hic.symm, hnec⟩]
    rw [hic] at hfamc'
    rw [inter_eq_left.mpr hfamc'.1]
    rw [T52_totalCost_sub owner C hC c hc i _ hfamc'.1,
      T52_totalCost_sub owner C hC c hc i _ hfamc.1] at hle
    linarith
  refine ⟨⟨hTruth, hIR, hNPT, hBud⟩, ?_⟩
  intro c hc
  obtain ⟨hfam, -, -⟩ := hsel c hc
  have key : ∀ j, j ≠ (sel c).1 → optI owner v B c j ≤ v (sel c).2 := by
    intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · exact hfam.2.1 j h
    · exact (hfam.2.2 j h).le
  exact ⟨hfam.1, key, fun j hj S hS hcost => (T52_le_optI owner v B c j S hS hcost).trans (key j hj)⟩
