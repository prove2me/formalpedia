-- Prove2me | solution 1 for DelayedGamesMAO.fact_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:02:18.553913+00:00
-- url     : https://prove2.me/submissions/9b9b24ec-e1b6-4214-be97-a96cd5a7e4ad

import Mathlib
import Definitions.hex_75.hex_64.Def_DelayedGamesMAO_newObs
import Definitions.hex_92.hex_dd.Def_DelayedGamesMAO_kappa
import Definitions.hex_ec.hex_f7.Def_DelayedGamesMAO_qmax
import Definitions.hex_66.hex_0b.Def_DelayedGamesMAO_dtot

set_option autoImplicit false

open DelayedGamesMAO

theorem solution (T : ℕ) (hT : 1 ≤ T) (d : ℕ → ℕ) (hd : ∀ t ∈ Finset.Icc 1 T, t + d t ≤ T) :
    ((∀ t ∈ Finset.Icc 1 T, kappaRun d t t = q d t) ∧
      (∀ s ∈ Finset.Icc 1 T, ∀ t t' : ℕ, s ≤ t → t ≤ t' → t' ≤ s + d s →
        kappaRun d s t ≤ kappaRun d s t') ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ s ∈ active d t,
        q d t ≤ kappaRun d s t ∧ kappaRun d s t ≤ kappa d s ∧ kappa d s ≤ qmax d T) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ s ∈ newObs d t, kappaRun d s t = kappa d s)) ∧
    (∑ t ∈ Finset.Icc 1 T, kappa d t ≤ T + 2 * dtot d T ∧
      ∀ a : ℕ → ℝ, (∀ t ∈ Finset.Icc 1 T, 0 ≤ a t) →
        ∑ t ∈ Finset.Icc 1 T, (kappa d t : ℝ) * a t ≤
          min ((qmax d T : ℝ) * ∑ t ∈ Finset.Icc 1 T, a t)
            (((T : ℝ) + 2 * (dtot d T : ℝ)) *
              (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) a)) := by
  have hpend_q : ∀ t, q d t = (pending d t).card + 1 := by
    intro t
    unfold q active
    rw [Finset.card_insert_of_notMem (by
      simp only [pending, Finset.mem_filter, Finset.mem_Icc]; omega)]
  have hmemA : ∀ t s, s ∈ active d t → s ≤ t ∧ t ≤ s + d s ∧ (1 ≤ t → 1 ≤ s) := by
    intro t s hs
    unfold active at hs
    rw [Finset.mem_insert] at hs
    rcases hs with h | h
    · subst h; exact ⟨le_rfl, by omega, fun h => h⟩
    · simp only [pending, Finset.mem_filter, Finset.mem_Icc] at h
      omega
  have hkq : ∀ s ∈ Finset.Icc 1 T, kappa d s ≤ qmax d T := by
    intro s hs
    unfold kappa kappaRun qmax
    apply Finset.sup_mono
    intro r hr
    have := hd s hs
    rw [Finset.mem_Icc] at hr hs ⊢
    omega
  have hkle : ∀ t ∈ Finset.Icc 1 T, kappa d t ≤ q d t + d t := by
    intro t ht
    unfold kappa kappaRun
    apply Finset.sup_le
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [hpend_q r, hpend_q t]
    have hsub : pending d r ⊆ pending d t ∪ Finset.Ico t r := by
      intro s hs
      simp only [pending, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
        Finset.mem_Ico] at hs ⊢
      omega
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ico] at this
    omega
  have hpsum : ∑ t ∈ Finset.Icc 1 T, (pending d t).card ≤ dtot d T := by
    unfold dtot
    have e : ∀ t ∈ Finset.Icc 1 T, (pending d t).card =
        ∑ s ∈ Finset.Icc 1 T, if (s < t ∧ t ≤ s + d s) then 1 else 0 := by
      intro t ht
      rw [← Finset.card_filter]
      congr 1
      ext s
      simp only [pending, Finset.mem_filter, Finset.mem_Icc]
      rw [Finset.mem_Icc] at ht
      omega
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro s hs
    rw [← Finset.card_filter]
    calc _ ≤ (Finset.Ioc s (s + d s)).card := Finset.card_le_card (by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at ht ⊢
          omega)
      _ = d s := by rw [Nat.card_Ioc]; omega
  have hsum : ∑ t ∈ Finset.Icc 1 T, kappa d t ≤ T + 2 * dtot d T := by
    have h1 := Finset.sum_le_sum hkle
    simp_rw [hpend_q] at h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hone : ∑ t ∈ Finset.Icc 1 T, 1 = T := by simp
    have hdt : ∑ t ∈ Finset.Icc 1 T, d t = dtot d T := rfl
    rw [hone, hdt] at h1
    omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hsum, ?_⟩
  · intro t _
    unfold kappaRun
    rw [Finset.Icc_self, Finset.sup_singleton]
  · intro s _ t t' h1 h2 h3
    unfold kappaRun
    apply Finset.sup_mono
    intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    omega
  · intro t ht s hs
    obtain ⟨h1, h2, h3⟩ := hmemA t s hs
    rw [Finset.mem_Icc] at ht
    refine ⟨?_, ?_, hkq s (Finset.mem_Icc.mpr ⟨h3 ht.1, by omega⟩)⟩
    · unfold kappaRun
      exact Finset.le_sup (f := q d) (Finset.mem_Icc.mpr ⟨h1, le_rfl⟩)
    · unfold kappa kappaRun
      apply Finset.sup_mono
      intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      omega
  · intro t _ s hs
    simp only [newObs, Finset.mem_filter] at hs
    unfold kappa
    rw [hs.2]
  · intro a ha
    have h1mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
    apply le_min
    · calc ∑ t ∈ Finset.Icc 1 T, (kappa d t : ℝ) * a t
          ≤ ∑ t ∈ Finset.Icc 1 T, (qmax d T : ℝ) * a t := Finset.sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkq t ht) (ha t ht)
        _ = _ := by rw [Finset.mul_sum]
    · have hsup : ∀ t ∈ Finset.Icc 1 T,
          a t ≤ (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) a :=
        fun t ht => Finset.le_sup' a ht
      have hsup0 : 0 ≤ (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) a :=
        le_trans (ha 1 h1mem) (hsup 1 h1mem)
      have hsum' : ∑ t ∈ Finset.Icc 1 T, (kappa d t : ℝ) ≤ (T : ℝ) + 2 * (dtot d T : ℝ) := by
        have h' : ((∑ t ∈ Finset.Icc 1 T, kappa d t : ℕ) : ℝ) ≤ ((T + 2 * dtot d T : ℕ) : ℝ) := by
          exact_mod_cast hsum
        push_cast at h'
        exact h'
      calc ∑ t ∈ Finset.Icc 1 T, (kappa d t : ℝ) * a t
          ≤ ∑ t ∈ Finset.Icc 1 T, (kappa d t : ℝ) *
              (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) a :=
            Finset.sum_le_sum fun t ht =>
              mul_le_mul_of_nonneg_left (hsup t ht) (Nat.cast_nonneg _)
        _ = (∑ t ∈ Finset.Icc 1 T, (kappa d t : ℝ)) *
              (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) a := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum' hsup0
