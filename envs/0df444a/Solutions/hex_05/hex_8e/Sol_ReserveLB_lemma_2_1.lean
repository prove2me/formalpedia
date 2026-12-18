-- Prove2me | solution 1 for ReserveLB.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T03:59:17.108671+00:00
-- url     : https://prove2.me/submissions/5a60cc1a-9415-4b8a-b672-2024d2412c5a

import Mathlib

open Finset

-- Peel off the lowest level, removing all ties at once. The weights may be signed.
private lemma weighted_excess {α : Type} (p w : α → ℝ) (q : ℝ)
    (s : Finset α) (b : ℝ) (hbq : b ≤ q)
    (hb : ∀ j ∈ s, b ≤ p j) (hq : ∀ j ∈ s, p j ≤ q)
    (ht : ∀ j ∈ s, ∑ k ∈ s with p j ≤ p k, w k ≤ 1) :
    ∑ j ∈ s, (p j - b) * w j ≤ q - b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using sub_nonneg.mpr hbq
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image p hs
    have htotal := ht a ha
    rw [filter_eq_self.mpr hmin] at htotal
    let t := s.filter fun j => p a < p j
    have hrest : ∑ j ∈ t, (p j - p a) * w j ≤ q - p a := by
      refine ih t (filter_ssubset.mpr ⟨a, ha, lt_irrefl _⟩) (p a) (hq a ha)
        (fun j hj => (mem_filter.mp hj).2.le) (fun j hj => hq j (mem_filter.mp hj).1) ?_
      intro j hj
      obtain ⟨hjs, haj⟩ := mem_filter.mp hj
      have he : t.filter (fun k => p j ≤ p k) = s.filter (fun k => p j ≤ p k) := by
        unfold t
        rw [filter_filter]
        exact filter_congr fun k _ => and_iff_right_of_imp (fun h => haj.trans_le h)
      rw [he]
      exact ht j hjs
    have he : ∑ j ∈ t, (p j - p a) * w j = ∑ j ∈ s, (p j - p a) * w j := by
      apply sum_filter_of_ne
      intro j hj hne
      exact (hmin j hj).lt_of_ne fun e => hne (by rw [e, sub_self, zero_mul])
    rw [he] at hrest
    calc
      _ = (∑ j ∈ s, (p j - p a) * w j) + (p a - b) * ∑ j ∈ s, w j := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [← add_mul, sub_add_sub_cancel]
      _ ≤ (q - p a) + (p a - b) * 1 :=
        add_le_add hrest (mul_le_mul_of_nonneg_left htotal (sub_nonneg.mpr (hb a ha)))
      _ = q - b := by rw [mul_one, sub_add_sub_cancel]

-- Each supported job can use a prefix of the machine's slots. Longer jobs
-- have shorter prefixes, so a matching controls every upper level set.
private lemma round_thresholds {m n : ℕ} (p y : Fin m → Fin n → ℝ)
    (hy : ∀ i j, 0 ≤ y i j) (hsum : ∀ j, ∑ i, y i j = 1)
    (s : Fin m → Finset (Fin n)) (hs : ∀ i j, j ∈ s i ↔ 0 < y i j) :
    ∃ π : Fin n → Fin m, (∀ j, j ∈ s (π j)) ∧
      ∀ i (r : ℝ), ∑ j ∈ s i with r ≤ p i j,
        ((if π j = i then (1 : ℝ) else 0) - y i j) ≤ 1 := by
  let cap (i : Fin m) (r : ℝ) := ⌈∑ j ∈ s i with r ≤ p i j, y i j⌉₊
  let slots (j : Fin n) : Finset (Σ _ : Fin m, ℕ) :=
    (univ.filter fun i => j ∈ s i).sigma fun i => range (cap i (p i j))
  have mem_slots (j : Fin n) (z : Σ _ : Fin m, ℕ) :
      z ∈ slots j ↔ j ∈ s z.1 ∧ z.2 < cap z.1 (p z.1 j) := by
    simp [slots]
  have hall (A : Finset (Fin n)) : A.card ≤ (A.biUnion slots).card := by
    let B (i : Fin m) := A.filter fun j => j ∈ s i
    let U : Finset (Σ _ : Fin m, ℕ) :=
      univ.sigma fun i => range ⌈∑ j ∈ B i, y i j⌉₊
    -- The shortest supported job in A sees at least A's entire mass here.
    have hsub : U ⊆ A.biUnion slots := by
      intro z hz
      have hz' : z.2 < ⌈∑ j ∈ B z.1, y z.1 j⌉₊ := mem_range.mp (mem_sigma.mp hz).2
      rcases (B z.1).eq_empty_or_nonempty with he | hne
      · simp [he] at hz'
      obtain ⟨j, hj, hmin⟩ := (B z.1).exists_min_image (p z.1) hne
      refine mem_biUnion.mpr ⟨j, (mem_filter.mp hj).1, (mem_slots j z).mpr
        ⟨(mem_filter.mp hj).2, hz'.trans_le (Nat.ceil_mono ?_)⟩⟩
      exact sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).2, hmin k hk⟩)
        (fun k _ _ => hy z.1 k)
    refine le_trans ?_ (card_le_card hsub)
    simp only [U, card_sigma, card_range]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    calc
      (A.card : ℝ) = ∑ i, ∑ j ∈ A, y i j := by rw [sum_comm]; simp [hsum]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        have he : ∑ j ∈ B i, y i j = ∑ j ∈ A, y i j :=
          sum_filter_of_ne fun j _ hj => (hs i j).mpr ((hy i j).lt_of_ne hj.symm)
        rw [he]
        exact Nat.le_ceil _
  obtain ⟨f, hf, hslot⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  have hfmem (j : Fin n) := (mem_slots j (f j)).mp (hslot j)
  refine ⟨fun j => (f j).1, fun j => (hfmem j).1, ?_⟩
  intro i r
  let T := (s i).filter fun j => r ≤ p i j
  have hc : (T.filter fun j => (f j).1 = i).card ≤ cap i r := by
    refine le_trans (card_le_card_of_injOn (t := range (cap i r)) (fun j => (f j).2)
      ?_ ?_) (card_range _).le
    · intro j hj
      obtain ⟨hjr, hji⟩ := mem_filter.mp hj
      have h := (hfmem j).2
      rw [hji] at h
      refine mem_range.mpr (h.trans_le (Nat.ceil_mono ?_))
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hy i k)
      intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hjr).2.trans (mem_filter.mp hk).2⟩
    · intro j hj k hk h
      exact hf (Sigma.ext ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) (heq_of_eq h))
  rw [sum_sub_distrib, sum_boole, sub_le_iff_le_add, add_comm]
  exact (Nat.cast_le.mpr hc).trans (Nat.ceil_lt_add_one (sum_nonneg fun k _ => hy i k)).le

theorem solution{m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (y : Fin m → Fin n → ℝ) (hy : ∀ i j, 0 ≤ y i j) (hsum : ∀ j, ∑ i, y i j = 1) :
    ∃ π : Fin n → Fin m, (∀ j, 0 < y (π j) j) ∧
      ∀ i, ∑ j ∈ Finset.univ.filter (fun j => π j = i), p i j ≤
        ∑ j, p i j * y i j + ⨆ j : {j : Fin n // 0 < y i j}, p i j.val := by
  let s (i : Fin m) := univ.filter fun j => 0 < y i j
  have hs : ∀ i j, j ∈ s i ↔ 0 < y i j := by simp [s]
  obtain ⟨π, hπ, ht⟩ := round_thresholds p y hy hsum s hs
  refine ⟨π, fun j => (hs _ _).mp (hπ j), ?_⟩
  intro i
  let q := ⨆ j : {j : Fin n // 0 < y i j}, p i j.val
  have hq : 0 ≤ q := Real.iSup_nonneg fun j => hp i j.val
  have hle : ∀ j ∈ s i, p i j ≤ q := fun j hj =>
    le_ciSup (Finite.bddAbove_range (fun k : {k : Fin n // 0 < y i k} => p i k.val))
      ⟨j, (hs i j).mp hj⟩
  have h := weighted_excess (p i) (fun j => (if π j = i then 1 else 0) - y i j)
    q (s i) 0 hq (fun j _ => hp i j) hle (fun j _ => ht i (p i j))
  simp only [sub_zero, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_filter] at h
  have he : (s i).filter (fun j => π j = i) = univ.filter (fun j => π j = i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun e => e ▸ hπ j
  rw [he, sub_le_iff_le_add, add_comm] at h
  exact h.trans (add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun j _ _ => mul_nonneg (hp i j) (hy i j)) le_rfl)