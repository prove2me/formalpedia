-- Prove2me | solution 1 for HolmesPeres2026.ex51_exp
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T18:11:57.780993+00:00
-- url     : https://prove2.me/submissions/d3e74a0f-441b-40f9-bbd1-535d370f2be0

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

open HolmesPeres2026

/-- Condition on a path: starts at `0`, ends at `curr`, has visited `0` exactly
`k` times, and has visited `1` iff `vis = true`. -/
def pcond {t : ℕ} (ω : Fin (t + 1) → Fin 2) (curr : Fin 2) (k : ℕ) (vis : Bool) : Prop :=
  ω 0 = 0 ∧ ω (Fin.last t) = curr ∧ visits ω 0 = k ∧ ((∃ s, ω s = 1) ↔ vis = true)

instance {t : ℕ} (curr : Fin 2) (k : ℕ) (vis : Bool) :
    DecidablePred (fun ω : Fin (t + 1) → Fin 2 => pcond ω curr k vis) :=
  fun ω => by unfold pcond; infer_instance

/-- Total weight of paths from `0` satisfying `pcond`. -/
def psum (q : ℝ) (t : ℕ) (curr : Fin 2) (k : ℕ) (vis : Bool) : ℝ :=
  ∑ ω : Fin (t + 1) → Fin 2,
    if pcond ω curr k vis then pathWeight (lazy alt q) ω else 0

lemma trans_apply (q : ℝ) (x y : Fin 2) :
    lazy alt q x y = if x = y then 1 - q else q := by
  fin_cases x <;> fin_cases y <;> simp [lazy, alt]

lemma visits_snoc {t : ℕ} (ω : Fin (t + 1) → Fin 2) (y v : Fin 2) :
    visits (Fin.snoc ω y : Fin (t + 1 + 1) → Fin 2) v = visits ω v + (if y = v then 1 else 0) := by
  unfold visits
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma visited_snoc {t : ℕ} (ω : Fin (t + 1) → Fin 2) (y : Fin 2) :
    (∃ s, (Fin.snoc ω y : Fin (t + 1 + 1) → Fin 2) s = 1) ↔ (∃ s, ω s = 1) ∨ y = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    induction s using Fin.lastCases with
    | last => exact Or.inr (by simpa using hs)
    | cast i => exact Or.inl ⟨i, by simpa using hs⟩
  · rintro (⟨s, hs⟩ | rfl)
    · exact ⟨s.castSucc, by simpa using hs⟩
    · exact ⟨Fin.last _, by simp⟩

lemma weight_snoc (q : ℝ) {t : ℕ} (ω : Fin (t + 1) → Fin 2) (y : Fin 2) :
    pathWeight (lazy alt q) (Fin.snoc ω y : Fin (t + 1 + 1) → Fin 2)
      = pathWeight (lazy alt q) ω * lazy alt q (ω (Fin.last t)) y := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have h1 : (Fin.snoc ω y : Fin (t + 1 + 1) → Fin 2) j.castSucc.castSucc = ω j.castSucc := @Fin.snoc_castSucc (t + 1) (fun _ => Fin 2) y ω j.castSucc
    have h2 : (Fin.snoc ω y : Fin (t + 1 + 1) → Fin 2) j.castSucc.succ = ω j.succ := by
      rw [← Fin.castSucc_succ]
      exact @Fin.snoc_castSucc (t + 1) (fun _ => Fin 2) y ω j.succ
    rw [h1, h2]
  · have h1 : (Fin.snoc ω y : Fin (t + 1 + 1) → Fin 2) (Fin.last t).castSucc = ω (Fin.last t) := @Fin.snoc_castSucc (t + 1) (fun _ => Fin 2) y ω (Fin.last t)
    have h2 : (Fin.snoc ω y : Fin (t + 1 + 1) → Fin 2) (Fin.last t).succ = y := by
      rw [Fin.succ_last]
      exact @Fin.snoc_last (t + 1) (fun _ => Fin 2) y ω
    rw [h1, h2]

lemma one_le_visits_of_start {t : ℕ} {ω : Fin (t + 1) → Fin 2} (h : ω 0 = 0) :
    1 ≤ visits ω 0 := by
  unfold visits
  rw [Finset.one_le_card]
  exact ⟨0, by simp [h]⟩

lemma two_le_visits {t : ℕ} (ht : 1 ≤ t) {ω : Fin (t + 1) → Fin 2}
    (h0 : ω 0 = 0) (hl : ω (Fin.last t) = 0) :
    2 ≤ visits ω 0 := by
  unfold visits
  have hne : (0 : Fin (t + 1)) ≠ Fin.last t := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hsub : ({0, Fin.last t} : Finset (Fin (t + 1)))
      ⊆ Finset.univ.filter (fun s => ω s = 0) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp [h0, hl]
  calc 2 = ({0, Fin.last t} : Finset (Fin (t + 1))).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma visits_add {t : ℕ} (ω : Fin (t + 1) → Fin 2) :
    visits ω 0 + visits ω 1 = t + 1 := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x <;> simp
  have hset : (Finset.univ.filter fun s => ω s = 1)
      = Finset.univ.filter (fun s => ¬ ω s = 0) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h hs; rw [h] at hs; exact absurd hs (by decide)
    · intro h
      rcases h01 (ω s) with h0 | h1
      · exact absurd h0 h
      · exact h1
  unfold visits
  rw [hset, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

lemma psum_eq_zero_of {q : ℝ} {t : ℕ} {curr : Fin 2} {k : ℕ} {vis : Bool}
    (h : ∀ ω : Fin (t + 1) → Fin 2, ¬ pcond ω curr k vis) :
    psum q t curr k vis = 0 :=
  Finset.sum_eq_zero fun ω _ => if_neg (h ω)

lemma psum_curr_one_false (q : ℝ) (t k : ℕ) :
    psum q t 1 k false = 0 := by
  apply psum_eq_zero_of
  intro ω h
  obtain ⟨-, hl, -, hvis⟩ := h
  have hex : ∃ s, ω s = 1 := ⟨Fin.last t, hl⟩
  have := hvis.mp hex
  simp at this

lemma psum_k_zero (q : ℝ) (t : ℕ) (curr : Fin 2) (vis : Bool) :
    psum q t curr 0 vis = 0 := by
  apply psum_eq_zero_of
  intro ω h
  obtain ⟨h0, -, hk, -⟩ := h
  have := one_le_visits_of_start h0
  omega

lemma psum_zero_one_true (q : ℝ) (t : ℕ) :
    psum q t 0 1 true = 0 := by
  apply psum_eq_zero_of
  intro ω h
  obtain ⟨h0, hl, hk, hvis⟩ := h
  by_cases ht : t = 0
  · subst ht
    have hnot : ¬ ∃ s : Fin (0 + 1), ω s = 1 := by
      rintro ⟨s, hs⟩
      have hs0 : s = 0 := by
        ext
        have hlt := s.isLt
        simp only [Fin.val_zero]
        omega
      rw [hs0, h0] at hs
      exact absurd hs (by decide)
    exact hnot (hvis.mpr rfl)
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    have := two_le_visits ht1 h0 hl
    omega

lemma psum_base_zero (q : ℝ) (curr : Fin 2) (k : ℕ) (vis : Bool) :
    psum q 0 curr k vis = if (curr = 0 ∧ k = 1 ∧ vis = false) then 1 else 0 := by
  unfold psum
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · by_cases hc : (curr = 0 ∧ k = 1 ∧ vis = false)
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      have hcond : pcond (t := 0) (fun _ => (0 : Fin 2)) 0 1 false := by
        refine ⟨rfl, rfl, ?_, ?_⟩
        · unfold visits
          simp
        · simp
      rw [if_pos hcond]
      simp [pathWeight]
    · have hkv : visits (t := 0) (fun _ => (0 : Fin 2)) (0 : Fin 2) = 1 := by
        unfold visits
        simp
      have hnotex : ¬ ∃ s : Fin (0 + 1), (fun _ => (0 : Fin 2)) s = 1 := by simp
      have hnot : ¬ pcond (t := 0) (fun _ => (0 : Fin 2)) curr k vis := by
        intro h
        obtain ⟨-, hc0, hk, hvis⟩ := h
        apply hc
        have hveq : vis = false := by
          cases vis with
          | false => rfl
          | true => exact absurd (hvis.mpr rfl) hnotex
        exact ⟨hc0.symm, by rw [← hk]; exact hkv.symm, hveq⟩
      rw [if_neg hnot, if_neg hc]
  · intro ω _ hω
    rw [if_neg]
    intro h
    apply hω
    obtain ⟨h0, -, -, -⟩ := h
    funext s
    have hs : s = 0 := by ext; simp [Fin.eq_zero]
    rw [hs]
    exact h0
  · simp


lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma psum_step_zero (q : ℝ) (t : ℕ) (k : ℕ) (vis : Bool) (hk : 1 ≤ k) :
    psum q (t + 1) 0 k vis
      = (1 - q) * psum q t 0 (k - 1) vis + q * psum q t 1 (k - 1) vis := by
  -- Reindex paths of length t+2 by their last step.
  have hreindex : psum q (t + 1) 0 k vis =
      ∑ y : Fin 2, ∑ ω' : Fin (t + 1) → Fin 2,
        if pcond (Fin.snoc ω' y : Fin (t + 1 + 1) → Fin 2) 0 k vis
        then pathWeight (lazy alt q) (Fin.snoc ω' y : Fin (t + 1 + 1) → Fin 2) else 0 := by
    unfold psum
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Fin 2))
      (fun ω => if pcond ω 0 k vis then pathWeight (lazy alt q) ω else 0)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ω' _ => ?_
    rfl
  -- Only the last step y = 0 contributes.
  have hcollapse : (∑ y : Fin 2, ∑ ω' : Fin (t + 1) → Fin 2,
        if pcond (Fin.snoc ω' y : Fin (t + 1 + 1) → Fin 2) 0 k vis
        then pathWeight (lazy alt q) (Fin.snoc ω' y : Fin (t + 1 + 1) → Fin 2) else 0)
      = ∑ ω' : Fin (t + 1) → Fin 2,
        if pcond (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) 0 k vis
        then pathWeight (lazy alt q) (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) else 0 := by
    rw [Fin.sum_univ_two]
    have h1 : (∑ ω' : Fin (t + 1) → Fin 2,
        if pcond (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) 0 k vis
        then pathWeight (lazy alt q) (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro ω' _
      rw [if_neg]
      intro h
      have hl := h.2.1
      rw [@Fin.snoc_last (t + 1) (fun _ => Fin 2) (1 : Fin 2) ω'] at hl
      exact absurd hl (by decide)
    rw [h1, add_zero]
  -- Transform each summand: predecessor condition and weight factorisation.
  have hterm : ∀ ω' : Fin (t + 1) → Fin 2,
      (if pcond (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) 0 k vis
        then pathWeight (lazy alt q) (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) else 0)
      = if pcond ω' (ω' (Fin.last t)) (k - 1) vis
        then pathWeight (lazy alt q) ω' * lazy alt q (ω' (Fin.last t)) 0 else 0 := by
    intro ω'
    have hstart : (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) 0 = ω' 0 := by simp
    have hlast : (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) (Fin.last (t + 1)) = 0 :=
      @Fin.snoc_last (t + 1) (fun _ => Fin 2) (0 : Fin 2) ω'
    have hvisits : visits (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) 0 = visits ω' 0 + 1 := by
      rw [visits_snoc]
      simp
    have hcond : pcond (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) 0 k vis
        ↔ pcond ω' (ω' (Fin.last t)) (k - 1) vis := by
      unfold pcond
      rw [hstart, hlast, hvisits]
      constructor
      · rintro ⟨h1, -, h3, h4⟩
        refine ⟨h1, rfl, by rw [← h3]; exact (Nat.add_sub_cancel _ _).symm, ?_⟩
        have hv := (visited_snoc ω' (0 : Fin 2))
        simp only [show ¬ ((0 : Fin 2) = 1) by decide, or_false] at hv
        rwa [hv] at h4
      · rintro ⟨h1, -, h3, h4⟩
        refine ⟨h1, rfl, by rw [h3]; exact Nat.sub_add_cancel hk, ?_⟩
        have hv := (visited_snoc ω' (0 : Fin 2))
        simp only [show ¬ ((0 : Fin 2) = 1) by decide, or_false] at hv
        rwa [hv]
    rw [if_congr hcond (weight_snoc q ω' 0) rfl]
  -- Split by the predecessor's last state x.
  have hsplit : ∀ ω' : Fin (t + 1) → Fin 2,
      (if pcond ω' (ω' (Fin.last t)) (k - 1) vis
        then pathWeight (lazy alt q) ω' * lazy alt q (ω' (Fin.last t)) 0 else 0)
      = ∑ x : Fin 2, if pcond ω' x (k - 1) vis
        then pathWeight (lazy alt q) ω' * lazy alt q x 0 else 0 := by
    intro ω'
    rcases fin2_eq_zero_or_one (ω' (Fin.last t)) with hx | hx
    · have h1ne : ¬ pcond ω' 1 (k - 1) vis := by
        intro h
        have := h.2.1
        rw [hx] at this
        exact absurd this (by decide)
      rw [Fin.sum_univ_two, if_neg h1ne, add_zero, hx]
    · have h0ne : ¬ pcond ω' 0 (k - 1) vis := by
        intro h
        have := h.2.1
        rw [hx] at this
        exact absurd this (by decide)
      rw [Fin.sum_univ_two, if_neg h0ne, zero_add, hx]
  have hfactor : ∀ x : Fin 2,
      (∑ ω' : Fin (t + 1) → Fin 2, if pcond ω' x (k - 1) vis
        then pathWeight (lazy alt q) ω' * lazy alt q x 0 else 0)
      = psum q t x (k - 1) vis * lazy alt q x 0 := by
    intro x
    unfold psum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs <;> simp_all
  calc psum q (t + 1) 0 k vis
      = ∑ ω' : Fin (t + 1) → Fin 2,
          if pcond (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) 0 k vis
          then pathWeight (lazy alt q) (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) else 0 := by
        rw [hreindex, hcollapse]
    _ = ∑ ω' : Fin (t + 1) → Fin 2, ∑ x : Fin 2, if pcond ω' x (k - 1) vis
          then pathWeight (lazy alt q) ω' * lazy alt q x 0 else 0 := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [hterm ω', hsplit ω']
    _ = ∑ x : Fin 2, ∑ ω' : Fin (t + 1) → Fin 2, if pcond ω' x (k - 1) vis
          then pathWeight (lazy alt q) ω' * lazy alt q x 0 else 0 := Finset.sum_comm
    _ = ∑ x : Fin 2, psum q t x (k - 1) vis * lazy alt q x 0 := by
        refine Finset.sum_congr rfl fun x _ => hfactor x
    _ = (1 - q) * psum q t 0 (k - 1) vis + q * psum q t 1 (k - 1) vis := by
        rw [Fin.sum_univ_two, trans_apply, trans_apply]
        simp
        ring

lemma psum_step_one_true (q : ℝ) (t : ℕ) (k : ℕ) :
    psum q (t + 1) 1 k true
      = q * (psum q t 0 k true + psum q t 0 k false)
        + (1 - q) * (psum q t 1 k true + psum q t 1 k false) := by
  have hreindex : psum q (t + 1) 1 k true =
      ∑ y : Fin 2, ∑ ω' : Fin (t + 1) → Fin 2,
        if pcond (Fin.snoc ω' y : Fin (t + 1 + 1) → Fin 2) 1 k true
        then pathWeight (lazy alt q) (Fin.snoc ω' y : Fin (t + 1 + 1) → Fin 2) else 0 := by
    unfold psum
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Fin 2))
      (fun ω => if pcond ω 1 k true then pathWeight (lazy alt q) ω else 0)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ω' _ => ?_
    rfl
  have hcollapse : (∑ y : Fin 2, ∑ ω' : Fin (t + 1) → Fin 2,
        if pcond (Fin.snoc ω' y : Fin (t + 1 + 1) → Fin 2) 1 k true
        then pathWeight (lazy alt q) (Fin.snoc ω' y : Fin (t + 1 + 1) → Fin 2) else 0)
      = ∑ ω' : Fin (t + 1) → Fin 2,
        if pcond (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) 1 k true
        then pathWeight (lazy alt q) (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) else 0 := by
    rw [Fin.sum_univ_two]
    have h0 : (∑ ω' : Fin (t + 1) → Fin 2,
        if pcond (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) 1 k true
        then pathWeight (lazy alt q) (Fin.snoc ω' 0 : Fin (t + 1 + 1) → Fin 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro ω' _
      rw [if_neg]
      intro h
      have hl := h.2.1
      rw [@Fin.snoc_last (t + 1) (fun _ => Fin 2) (0 : Fin 2) ω'] at hl
      exact absurd hl (by decide)
    rw [h0, zero_add]
  have hterm : ∀ ω' : Fin (t + 1) → Fin 2,
      (if pcond (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) 1 k true
        then pathWeight (lazy alt q) (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) else 0)
      = if (ω' 0 = 0 ∧ visits ω' 0 = k)
        then pathWeight (lazy alt q) ω' * lazy alt q (ω' (Fin.last t)) 1 else 0 := by
    intro ω'
    have hstart : (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) 0 = ω' 0 := by simp
    have hlast : (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) (Fin.last (t + 1)) = 1 :=
      @Fin.snoc_last (t + 1) (fun _ => Fin 2) (1 : Fin 2) ω'
    have hvisits : visits (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) 0 = visits ω' 0 := by
      rw [visits_snoc]
      simp
    have hcond : pcond (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) 1 k true
        ↔ (ω' 0 = 0 ∧ visits ω' 0 = k) := by
      unfold pcond
      rw [hstart, hlast, hvisits]
      constructor
      · rintro ⟨h1, -, h3, -⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨h1, rfl, h3, ?_⟩
        have hv := visited_snoc ω' (1 : Fin 2)
        simp at hv
        exact iff_of_true hv rfl
    rw [if_congr hcond (weight_snoc q ω' 1) rfl]
  have hsplit : ∀ ω' : Fin (t + 1) → Fin 2,
      (if (ω' 0 = 0 ∧ visits ω' 0 = k)
        then pathWeight (lazy alt q) ω' * lazy alt q (ω' (Fin.last t)) 1 else 0)
      = ∑ x : Fin 2, ∑ b : Bool, if pcond ω' x k b
        then pathWeight (lazy alt q) ω' * lazy alt q x 1 else 0 := by
    intro ω'
    have hprod : (∑ x : Fin 2, ∑ b : Bool, if pcond ω' x k b
          then pathWeight (lazy alt q) ω' * lazy alt q x 1 else 0)
        = ∑ p : Fin 2 × Bool, if pcond ω' p.1 k p.2
          then pathWeight (lazy alt q) ω' * lazy alt q p.1 1 else 0 :=
      (Fintype.sum_prod_type (fun p : Fin 2 × Bool => if pcond ω' p.1 k p.2 then pathWeight (lazy alt q) ω' * lazy alt q p.1 1 else 0)).symm
    rw [hprod]
    -- The single contributing pair is (last state, decided visited flag).
    have hsingle : ∀ p : Fin 2 × Bool, p ≠ (ω' (Fin.last t), decide (∃ s, ω' s = 1)) →
        (if pcond ω' p.1 k p.2 then pathWeight (lazy alt q) ω' * lazy alt q p.1 1 else 0) = 0 := by
      intro p hp
      rw [if_neg]
      intro h
      apply hp
      obtain ⟨-, hl, -, hvis⟩ := h
      have hb : p.2 = decide (∃ s, ω' s = 1) := by
        cases hb2 : p.2 with
        | false =>
          have hnot : ¬ ∃ s, ω' s = 1 := by
            intro hex
            have := hvis.mp hex
            rw [hb2] at this
            simp at this
          simp [hnot]
        | true =>
          have hex : ∃ s, ω' s = 1 := hvis.mpr (by rw [hb2])
          simp [hex]
      exact Prod.ext hl.symm hb
    rw [Finset.sum_eq_single (ω' (Fin.last t), decide (∃ s, ω' s = 1))]
    · have hcond : pcond ω' (ω' (Fin.last t)) k (decide (∃ s, ω' s = 1))
          ↔ (ω' 0 = 0 ∧ visits ω' 0 = k) := by
        unfold pcond
        simp
      dsimp only
      rw [if_congr hcond.symm rfl rfl]
    · intro p _ hp
      exact hsingle p hp
    · simp
  have hfactor : ∀ x : Fin 2, ∀ b : Bool,
      (∑ ω' : Fin (t + 1) → Fin 2, if pcond ω' x k b
        then pathWeight (lazy alt q) ω' * lazy alt q x 1 else 0)
      = psum q t x k b * lazy alt q x 1 := by
    intro x b
    unfold psum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs <;> simp_all
  calc psum q (t + 1) 1 k true
      = ∑ ω' : Fin (t + 1) → Fin 2,
          if pcond (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) 1 k true
          then pathWeight (lazy alt q) (Fin.snoc ω' 1 : Fin (t + 1 + 1) → Fin 2) else 0 := by
        rw [hreindex, hcollapse]
    _ = ∑ ω' : Fin (t + 1) → Fin 2, ∑ x : Fin 2, ∑ b : Bool, if pcond ω' x k b
          then pathWeight (lazy alt q) ω' * lazy alt q x 1 else 0 := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [hterm ω', hsplit ω']
    _ = ∑ x : Fin 2, ∑ b : Bool, ∑ ω' : Fin (t + 1) → Fin 2, if pcond ω' x k b
          then pathWeight (lazy alt q) ω' * lazy alt q x 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : Fin 2, ∑ b : Bool, psum q t x k b * lazy alt q x 1 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => hfactor x b
    _ = q * (psum q t 0 k true + psum q t 0 k false)
        + (1 - q) * (psum q t 1 k true + psum q t 1 k false) := by
        rw [Fin.sum_univ_two]
        simp only [Fintype.sum_bool, trans_apply]
        simp
        ring


lemma Aform (q : ℝ) (t : ℕ) : psum q t 0 (t + 1) false = (1 - q) ^ t := by
  induction t with
  | zero => simp [psum_base_zero]
  | succ t ih =>
    have hstep := psum_step_zero q t (t + 2) false (by omega)
    rw [hstep, psum_curr_one_false, show t + 2 - 1 = t + 1 by omega, ih]
    simp [pow_succ, mul_comm]

lemma Dform (q : ℝ) (t : ℕ) : psum q t 0 1 false = if t = 0 then 1 else 0 := by
  induction t with
  | zero => simp [psum_base_zero]
  | succ t _ih =>
    have hstep := psum_step_zero q t 1 false (le_refl 1)
    rw [hstep, psum_k_zero, psum_k_zero]
    simp

lemma Eform (q : ℝ) (t : ℕ) : psum q t 0 2 false = if t = 1 then (1 - q) else 0 := by
  induction t with
  | zero => simp [psum_base_zero]
  | succ t _ih =>
    have hstep := psum_step_zero q t 2 false (by omega)
    rw [hstep, psum_curr_one_false, Dform]
    by_cases ht : t = 0
    · subst ht
      simp
    · rw [if_neg ht, if_neg (show t + 1 ≠ 1 by omega)]
      simp

lemma Bform (q : ℝ) (t : ℕ) :
    psum q t 1 1 true = if t = 0 then 0 else q * (1 - q) ^ (t - 1) := by
  induction t with
  | zero => simp [psum_base_zero]
  | succ t ih =>
    rw [psum_step_one_true, psum_zero_one_true, psum_curr_one_false, Dform]
    by_cases ht : t = 0
    · subst ht
      simp [psum_base_zero]
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
      rw [if_neg ht] at ih
      simp only [if_neg ht]
      rw [if_neg (show t + 1 ≠ 0 by omega), ih]
      have hpow : (1 - q) ^ (t - 1) * (1 - q) = (1 - q) ^ t := by
        rw [← pow_succ, Nat.sub_add_cancel ht1]
      have e : t + 1 - 1 = t := Nat.add_sub_cancel t 1
      rw [e]
      linear_combination q * hpow

lemma C0form (q : ℝ) (t : ℕ) :
    psum q t 0 2 true = if t < 2 then 0 else q ^ 2 * (1 - q) ^ (t - 2) := by
  induction t with
  | zero => simp [psum_base_zero]
  | succ t _ih =>
    have hstep := psum_step_zero q t 2 true (by omega)
    rw [hstep, psum_zero_one_true, Bform]
    by_cases ht : t = 0
    · subst ht
      simp
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
      simp only [if_neg ht]
      rw [if_neg (show ¬ (t + 1 < 2) by omega)]
      have e : t + 1 - 2 = t - 1 := by omega
      rw [e]
      ring

lemma C1form (q : ℝ) (t : ℕ) :
    psum q t 1 2 true
      = if t < 2 then 0
        else q * (1 - q) ^ (t - 1) + ((t - 2 : ℕ) : ℝ) * q ^ 3 * (1 - q) ^ (t - 3) := by
  induction t with
  | zero => simp [psum_base_zero]
  | succ t ih =>
    rw [psum_step_one_true, C0form, Eform, psum_curr_one_false]
    by_cases ht0 : t = 0
    · subst ht0
      simp [psum_base_zero]
    · by_cases ht1 : t = 1
      · subst ht1
        simp only [if_pos (show (1 : ℕ) < 2 by omega)] at ih
        simp [ih]
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
        rw [ih]
        simp only [if_neg (show ¬ (2 + s < 2) by omega),
          if_neg (show (2 + s : ℕ) ≠ 1 by omega),
          if_neg (show ¬ (2 + s + 1 < 2) by omega)]
        by_cases hs : s = 0
        · subst hs
          simp
          ring
        · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ s by omega)
          have e1 : 2 + (1 + u) - 1 = u + 2 := by omega
          have e2 : 2 + (1 + u) - 2 = u + 1 := by omega
          have e3 : 2 + (1 + u) - 3 = u := by omega
          have e4 : 2 + (1 + u) + 1 - 1 = u + 3 := by omega
          have e5 : 2 + (1 + u) + 1 - 2 = u + 2 := by omega
          have e6 : 2 + (1 + u) + 1 - 3 = u + 1 := by omega
          have e7 : 2 + (1 + u) - 3 = u := e3
          rw [e1, e2, e3, e4, e5, e6]
          push_cast
          ring

lemma covered_iff {t : ℕ} (ω : Fin (t + 1) → Fin 2) :
    Covered ![3, 1] ω ↔ 3 ≤ visits ω 0 ∧ 1 ≤ visits ω 1 := by
  unfold Covered
  rw [Fin.forall_fin_two]
  simp


lemma coverTail_eq_sum (q : ℝ) (t : ℕ) :
    coverTail (lazy alt q) 0 ![3, 1] t =
      psum q t 0 (t + 1) false + psum q t 1 1 true
        + psum q t 0 2 true + psum q t 1 2 true := by
  unfold coverTail psum
  rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hv1pos : (∃ s, ω s = 1) → 1 ≤ visits ω 1 := by
    intro h
    obtain ⟨s, hs⟩ := h
    unfold visits
    rw [Finset.one_le_card]
    exact ⟨s, by simp [hs]⟩
  have hv1zero : ¬ (∃ s, ω s = 1) → visits ω 1 = 0 := by
    intro h
    unfold visits
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    simp at hs
    exact h ⟨s, hs⟩
  have hsum := visits_add ω
  by_cases hstart : ω 0 = 0
  · have hk0pos := one_le_visits_of_start hstart
    by_cases hvis : ∃ s, ω s = 1
    · -- visited 1
      have hk1pos := hv1pos hvis
      have hiffT : ((∃ s, ω s = 1) ↔ true = true) := iff_of_true hvis rfl
      have hnotvisF : ¬ pcond ω 0 (t + 1) false := by
        intro h
        have := h.2.2.2.mp hvis
        simp at this
      by_cases hk1eq : visits ω 0 = 1
      · by_cases hcurr : ω (Fin.last t) = 1
        · have hncov : ¬ Covered ![3, 1] ω := by
            rw [covered_iff]
            omega
          rw [if_pos ⟨hstart, hncov⟩, if_neg hnotvisF,
            if_pos ⟨hstart, hcurr, hk1eq, hiffT⟩,
            if_neg (show ¬ pcond ω 0 2 true from fun h => by have := h.2.2.1; omega),
            if_neg (show ¬ pcond ω 1 2 true from fun h => by have := h.2.2.1; omega)]
          simp
        · exfalso
          have hcurr0 : ω (Fin.last t) = 0 := by
            rcases fin2_eq_zero_or_one (ω (Fin.last t)) with h | h
            · exact h
            · exact absurd h hcurr
          by_cases ht : t = 0
          · subst ht
            obtain ⟨s, hs⟩ := hvis
            have hs0 : s = 0 := by
              ext
              have hlt := s.isLt
              simp only [Fin.val_zero]
              omega
            rw [hs0, hstart] at hs
            exact absurd hs (by decide)
          · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
            have := two_le_visits ht1 hstart hcurr0
            omega
      · by_cases hk2eq : visits ω 0 = 2
        · have hncov : ¬ Covered ![3, 1] ω := by
            rw [covered_iff]
            omega
          by_cases hcurr : ω (Fin.last t) = 1
          · rw [if_pos ⟨hstart, hncov⟩, if_neg hnotvisF,
              if_neg (show ¬ pcond ω 1 1 true from fun h => by have := h.2.2.1; omega),
              if_neg (show ¬ pcond ω 0 2 true from fun h => by
                have h2 := h.2.1
                rw [hcurr] at h2
                exact absurd h2 (by decide)),
              if_pos ⟨hstart, hcurr, hk2eq, hiffT⟩]
            simp
          · have hcurr0 : ω (Fin.last t) = 0 := by
              rcases fin2_eq_zero_or_one (ω (Fin.last t)) with h | h
              · exact h
              · exact absurd h hcurr
            rw [if_pos ⟨hstart, hncov⟩, if_neg hnotvisF,
              if_neg (show ¬ pcond ω 1 1 true from fun h => by have := h.2.2.1; omega),
              if_pos ⟨hstart, hcurr0, hk2eq, hiffT⟩,
              if_neg (show ¬ pcond ω 1 2 true from fun h => by
                have h2 := h.2.1
                rw [hcurr0] at h2
                exact absurd h2 (by decide))]
            simp
        · have hk0ge : 3 ≤ visits ω 0 := by omega
          have hcov : Covered ![3, 1] ω := (covered_iff ω).mpr ⟨hk0ge, hk1pos⟩
          rw [if_neg (show ¬ (ω 0 = 0 ∧ ¬ Covered ![3, 1] ω) from fun h => h.2 hcov),
            if_neg hnotvisF,
            if_neg (show ¬ pcond ω 1 1 true from fun h => by have := h.2.2.1; omega),
            if_neg (show ¬ pcond ω 0 2 true from fun h => by have := h.2.2.1; omega),
            if_neg (show ¬ pcond ω 1 2 true from fun h => by have := h.2.2.1; omega)]
          simp
    · -- never visited 1: the all-zero path category
      have hk1 : visits ω 1 = 0 := hv1zero hvis
      have hk0 : visits ω 0 = t + 1 := by omega
      have hcurr0 : ω (Fin.last t) = 0 := by
        rcases fin2_eq_zero_or_one (ω (Fin.last t)) with h | h
        · exact h
        · exact absurd ⟨Fin.last t, h⟩ hvis
      have hncov : ¬ Covered ![3, 1] ω := by
        rw [covered_iff]
        omega
      have hiffF : ((∃ s, ω s = 1) ↔ false = true) := iff_of_false hvis (by simp)
      rw [if_pos ⟨hstart, hncov⟩,
        if_pos ⟨hstart, hcurr0, hk0, hiffF⟩,
        if_neg (show ¬ pcond ω 1 1 true from fun h => hvis (h.2.2.2.mpr rfl)),
        if_neg (show ¬ pcond ω 0 2 true from fun h => hvis (h.2.2.2.mpr rfl)),
        if_neg (show ¬ pcond ω 1 2 true from fun h => hvis (h.2.2.2.mpr rfl))]
      simp
  · rw [if_neg (show ¬ (ω 0 = 0 ∧ ¬ Covered ![3, 1] ω) from fun h => hstart h.1),
      if_neg (show ¬ pcond ω 0 (t + 1) false from fun h => hstart h.1),
      if_neg (show ¬ pcond ω 1 1 true from fun h => hstart h.1),
      if_neg (show ¬ pcond ω 0 2 true from fun h => hstart h.1),
      if_neg (show ¬ pcond ω 1 2 true from fun h => hstart h.1)]
    simp

lemma tail_formula (q : ℝ) (t : ℕ) :
    coverTail (lazy alt q) 0 ![3, 1] t =
      if t < 2 then 1
      else (1 - q) ^ t + 2 * q * (1 - q) ^ (t - 1) + q ^ 2 * (1 - q) ^ (t - 2)
        + ((t - 2 : ℕ) : ℝ) * q ^ 3 * (1 - q) ^ (t - 3) := by
  rw [coverTail_eq_sum, Aform, Bform, C0form, C1form]
  by_cases ht : t < 2
  · rw [if_pos ht]
    interval_cases t
    · simp
    · simp
  · rw [if_neg ht]
    have ht0 : t ≠ 0 := by omega
    simp only [if_neg ht0, if_neg ht]
    ring


lemma summable_pow_sub_one (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Summable fun t : ℕ => (t : ℝ) * (1 - q) ^ (t - 1) := by
  have hr0 : (0 : ℝ) ≤ 1 - q := by linarith
  have hr1 : (1 - q) < 1 := by linarith
  have hnorm : ‖(1 - q : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 - q : ℝ)) hnorm).summable
  have h2 := summable_geometric_of_lt_one hr0 hr1
  have hshift : Summable fun t : ℕ => ((t + 1 : ℕ) : ℝ) * (1 - q) ^ (t + 1 - 1) := by
    refine (h1.add h2).congr fun t => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  exact (summable_nat_add_iff 1).mp hshift

lemma tsum_pow_sub_one (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑' t : ℕ, (t : ℝ) * (1 - q) ^ (t - 1))
      = (1 - q) / (1 - (1 - q)) ^ 2 + (1 - (1 - q))⁻¹ := by
  have hr0 : (0 : ℝ) ≤ 1 - q := by linarith
  have hr1 : (1 - q) < 1 := by linarith
  have hnorm : ‖(1 - q : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  rw [Summable.tsum_eq_zero_add (summable_pow_sub_one q hq0 hq1)]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hcong : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) * (1 - q) ^ (t + 1 - 1)
      = (t : ℝ) * (1 - q) ^ t + (1 - q) ^ t := by
    intro t
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  rw [tsum_congr hcong,
    Summable.tsum_add (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
      (summable_geometric_of_lt_one hr0 hr1),
    tsum_coe_mul_geometric_of_norm_lt_one hnorm,
    tsum_geometric_of_lt_one hr0 hr1]

lemma tail_shift_formula (q : ℝ) (t : ℕ) :
    coverTail (lazy alt q) 0 ![3, 1] (t + 2) =
      (1 - q) ^ (t + 2) + 2 * q * (1 - q) ^ (t + 1) + q ^ 2 * (1 - q) ^ t
        + (t : ℝ) * q ^ 3 * (1 - q) ^ (t - 1) := by
  rw [tail_formula, if_neg (show ¬ (t + 2 < 2) by omega),
    show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega,
    show t + 2 - 3 = t - 1 by omega]

lemma summable_tail_shift (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Summable fun t : ℕ => coverTail (lazy alt q) 0 ![3, 1] (t + 2) := by
  have hr0 : (0 : ℝ) ≤ 1 - q := by linarith
  have hr1 : (1 - q) < 1 := by linarith
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have hs1 : Summable fun t : ℕ => (1 - q) ^ (t + 2) :=
    (summable_nat_add_iff 2).mpr hgeom
  have hs2 : Summable fun t : ℕ => 2 * q * (1 - q) ^ (t + 1) :=
    ((summable_nat_add_iff 1).mpr hgeom).mul_left (2 * q)
  have hs3 : Summable fun t : ℕ => q ^ 2 * (1 - q) ^ t := hgeom.mul_left _
  have hs4 : Summable fun t : ℕ => (t : ℝ) * q ^ 3 * (1 - q) ^ (t - 1) := by
    refine ((summable_pow_sub_one q hq0 hq1).mul_left (q ^ 3)).congr fun t => ?_
    ring
  refine (((hs1.add hs2).add hs3).add hs4).congr fun t => ?_
  rw [tail_shift_formula]

lemma tsum_tail_shift (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑' t : ℕ, coverTail (lazy alt q) 0 ![3, 1] (t + 2)) =
      (1 - q) ^ 2 * (1 - (1 - q))⁻¹ + 2 * q * (1 - q) * (1 - (1 - q))⁻¹
        + q ^ 2 * (1 - (1 - q))⁻¹
        + q ^ 3 * ((1 - q) / (1 - (1 - q)) ^ 2 + (1 - (1 - q))⁻¹) := by
  have hr0 : (0 : ℝ) ≤ 1 - q := by linarith
  have hr1 : (1 - q) < 1 := by linarith
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have hs1 : Summable fun t : ℕ => (1 - q) ^ (t + 2) :=
    (summable_nat_add_iff 2).mpr hgeom
  have hs2 : Summable fun t : ℕ => 2 * q * (1 - q) ^ (t + 1) :=
    ((summable_nat_add_iff 1).mpr hgeom).mul_left (2 * q)
  have hs3 : Summable fun t : ℕ => q ^ 2 * (1 - q) ^ t := hgeom.mul_left _
  have hs4 : Summable fun t : ℕ => (t : ℝ) * q ^ 3 * (1 - q) ^ (t - 1) := by
    refine ((summable_pow_sub_one q hq0 hq1).mul_left (q ^ 3)).congr fun t => ?_
    ring
  have e1 : (∑' t : ℕ, (1 - q) ^ (t + 2)) = (1 - q) ^ 2 * (1 - (1 - q))⁻¹ := by
    have hcong : ∀ t : ℕ, (1 - q) ^ (t + 2) = (1 - q) ^ 2 * (1 - q) ^ t := by
      intro t
      rw [pow_add]
      ring
    rw [tsum_congr hcong, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have e2 : (∑' t : ℕ, 2 * q * (1 - q) ^ (t + 1))
      = 2 * q * (1 - q) * (1 - (1 - q))⁻¹ := by
    have hcong : ∀ t : ℕ, 2 * q * (1 - q) ^ (t + 1)
        = (2 * q * (1 - q)) * (1 - q) ^ t := by
      intro t
      rw [pow_succ']
      ring
    rw [tsum_congr hcong, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have e3 : (∑' t : ℕ, q ^ 2 * (1 - q) ^ t) = q ^ 2 * (1 - (1 - q))⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have e4 : (∑' t : ℕ, (t : ℝ) * q ^ 3 * (1 - q) ^ (t - 1))
      = q ^ 3 * ((1 - q) / (1 - (1 - q)) ^ 2 + (1 - (1 - q))⁻¹) := by
    have hcong : ∀ t : ℕ, (t : ℝ) * q ^ 3 * (1 - q) ^ (t - 1)
        = q ^ 3 * ((t : ℝ) * (1 - q) ^ (t - 1)) := by
      intro t
      ring
    rw [tsum_congr hcong, tsum_mul_left, tsum_pow_sub_one q hq0 hq1]
  rw [tsum_congr (fun t => tail_shift_formula q t),
    Summable.tsum_add ((hs1.add hs2).add hs3) hs4,
    Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2, e1, e2, e3, e4]

theorem solution {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    expCover (lazy alt q) 0 ![3, 1] = q + 2 + 1 / q := by
  obtain ⟨hq0, hq1⟩ := hq
  have hsumm : Summable fun t : ℕ => coverTail (lazy alt q) 0 ![3, 1] t :=
    (summable_nat_add_iff 2).mp (summable_tail_shift q hq0 hq1)
  have ht0 : coverTail (lazy alt q) 0 ![3, 1] 0 = 1 := by simp [tail_formula]
  have ht1 : coverTail (lazy alt q) 0 ![3, 1] 1 = 1 := by simp [tail_formula]
  unfold expCover
  rw [← Summable.sum_add_tsum_nat_add 2 hsumm, tsum_tail_shift q hq0 hq1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ht0, ht1, zero_add]
  have hqne : q ≠ 0 := ne_of_gt hq0
  have e : (1 : ℝ) - (1 - q) = q := by ring
  rw [e]
  field_simp
  ring
