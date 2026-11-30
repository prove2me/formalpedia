-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:57:59.865888+00:00
-- url     : https://prove2.me/submissions/45e8808a-d060-41e0-82d8-3a41a8bd5c93

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic.L43
open SwitchingRegret.Dyadic

theorem div_eq_iff' {a b k : ℕ} (hb : 0 < b) : a / b = k ↔ k * b ≤ a ∧ a < k * b + b := by
  constructor
  · rintro rfl
    refine ⟨Nat.div_mul_le_self a b, ?_⟩
    have := (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self (a / b))
    simpa [Nat.succ_mul] using this
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · have : a / b < k + 1 := (Nat.div_lt_iff_lt_mul hb).2 (by rw [Nat.succ_mul]; exact h2)
      omega
    · exact (Nat.le_div_iff_mul_le hb).2 h1

theorem mem_rounds_iff {T : ℕ} (J : Dyad T) (t : ℕ) :
    t ∈ rounds J ↔ 1 ≤ t ∧ (t - 1) / 2 ^ J.2.val = J.1.val := by
  have hb : 0 < 2 ^ J.2.val := by positivity
  rw [div_eq_iff' hb]
  simp only [rounds, first, last, Finset.mem_Icc, add_mul, one_mul]
  generalize J.1.val * 2 ^ J.2.val = x
  generalize 2 ^ J.2.val = b at hb
  omega

theorem rounds_card {T : ℕ} (J : Dyad T) : (rounds J).card = 2 ^ J.2.val := by
  simp only [rounds, first, last, Nat.card_Icc, add_mul, one_mul]
  generalize J.1.val * 2 ^ J.2.val = x
  generalize 2 ^ J.2.val = b
  omega

theorem rounds_inj {T : ℕ} {J J' : Dyad T} (h : rounds J = rounds J') : J = J' := by
  have hc := rounds_card J
  rw [h, rounds_card] at hc
  have hh : J'.2.val = J.2.val := Nat.pow_right_injective (le_refl 2) hc
  have hm : first J ∈ rounds J' := by
    rw [← h]; simp [rounds, first, last, Finset.mem_Icc, add_mul, Nat.one_le_two_pow]
  rw [mem_rounds_iff] at hm
  have hk : (first J - 1) / 2 ^ J.2.val = J.1.val := by
    simp [first, Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ J.2.val)]
  rw [hh] at hm
  exact Prod.ext (Fin.ext (by rw [← hk, hm.2])) (Fin.ext hh.symm)

theorem nested {T : ℕ} {J J' : Dyad T} {t : ℕ} (ht : t ∈ rounds J) (ht' : t ∈ rounds J')
    (hle : J.2.val ≤ J'.2.val) : rounds J ⊆ rounds J' := by
  intro s hs
  rw [mem_rounds_iff] at ht ht' hs ⊢
  refine ⟨hs.1, ?_⟩
  have hp : 2 ^ J'.2.val = 2 ^ J.2.val * 2 ^ (J'.2.val - J.2.val) := by
    rw [← pow_add]; congr 1; omega
  rw [hp, ← Nat.div_div_eq_div_mul, hs.2]
  rw [hp, ← Nat.div_div_eq_div_mul, ht.2] at ht'
  exact ht'.2

def IsCand {K : ℕ} (T tau n : ℕ) (u : ℕ → Fin K) (J : Dyad T) : Prop :=
  last J ≤ T ∧ tau ≤ first J ∧ last J ≤ n ∧ constantOn u J

theorem mem_cover {K T tau n : ℕ} {u : ℕ → Fin K} {J : Dyad T} :
    J ∈ cover T tau n u ↔ IsCand T tau n u J ∧
      ∀ J', IsCand T tau n u J' → rounds J ⊆ rounds J' → rounds J' ⊆ rounds J := by
  rw [cover]
  simp only [Finset.mem_filter]
  simp only [future, dyadics, Finset.mem_filter, IsCand, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    exact ⟨⟨h1, h2, h3, h4⟩, fun J' hJ' => h5 J' ⟨⟨hJ'.1, hJ'.2.1⟩, hJ'.2.2.1, hJ'.2.2.2⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, fun J' hJ' => h5 J' ⟨hJ'.1.1, hJ'.1.2, hJ'.2.1, hJ'.2.2⟩⟩

theorem log_bound {T : ℕ} (hT : 2 ≤ T) : 2 * (Nat.log 2 T + 1) ≤ L T := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h1 : ((Nat.log 2 T : ℕ) : ℝ) * Real.log 2 ≤ Real.log T := by
    have hp : 2 ^ Nat.log 2 T ≤ T := Nat.pow_log_le_self 2 (by omega)
    have : ((2 ^ Nat.log 2 T : ℕ) : ℝ) ≤ T := by exact_mod_cast hp
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    simpa using this
  have h2 := Real.log_two_gt_d9
  have h3 : Real.log 2 ≤ Real.log T :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hN : (0 : ℝ) ≤ (Nat.log 2 T : ℕ) := Nat.cast_nonneg _
  have hmain : (2 * ((Nat.log 2 T : ℕ) + 1 : ℝ)) ≤ 8 * Real.log T := by
    nlinarith [mul_le_mul_of_nonneg_left h2.le hN]
  have hL : 8 * Real.log T ≤ (L T : ℝ) := Nat.le_ceil _
  have : ((2 * (Nat.log 2 T + 1) : ℕ) : ℝ) ≤ (L T : ℝ) := by push_cast; linarith
  exact_mod_cast this

end SwitchingRegret.Dyadic.L43

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.L43

theorem solution {K T : ℕ} (hK : 2 ≤ K) (hT : K < T)
    (S : ℕ) (hS : S < T) (u : ℕ → Fin K) (hu : switches T u ≤ S)
    (tau n : ℕ) (htau : 1 ≤ tau) (hn : tau ≤ n) (hnT : n ≤ T) :
    (∀ t : ℕ, (∃! J : Dyad T, J ∈ cover T tau n u ∧ t ∈ rounds J) ↔ t ∈ Finset.Icc tau n) ∧
      (∀ J ∈ cover T tau n u, constantOn u J) ∧
      (cover T tau n u).card ≤ (S + 1) * L T := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨J, ⟨hJ, ht⟩, -⟩
      rw [mem_cover] at hJ
      obtain ⟨⟨_, h2, h3, _⟩, _⟩ := hJ
      simp only [rounds, Finset.mem_Icc] at ht
      simp only [Finset.mem_Icc]; omega
    · intro ht
      classical
      rw [Finset.mem_Icc] at ht
      -- candidates containing t
      set C : Finset (Dyad T) := Finset.univ.filter
        (fun J => IsCand T tau n u J ∧ t ∈ rounds J) with hC
      have J0mem : ((⟨t - 1, by omega⟩, ⟨0, by omega⟩) : Dyad T) ∈ C := by
        simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and, IsCand, constantOn,
          rounds, first, last, Finset.mem_Icc]
        simp only [pow_zero, mul_one]
        refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
        intro s hs; congr 1; omega
      obtain ⟨J, hJC, hJmax⟩ := Finset.exists_max_image C (fun J => (rounds J).card) ⟨_, J0mem⟩
      simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hJC hJmax
      have hJcov : J ∈ cover T tau n u := by
        rw [mem_cover]
        refine ⟨hJC.1, fun J' hJ' hsub => ?_⟩
        have hle := hJmax J' ⟨hJ', hsub hJC.2⟩
        exact (Finset.eq_of_subset_of_card_le hsub hle).symm.le
      refine ⟨J, ⟨hJcov, hJC.2⟩, ?_⟩
      rintro J' ⟨hJ'cov, htJ'⟩
      have key : ∀ A B : Dyad T, A ∈ cover T tau n u → B ∈ cover T tau n u → t ∈ rounds A →
          t ∈ rounds B → A.2.val ≤ B.2.val → A = B := by
        intro A B hA hB htA htB hle
        have hsub := nested htA htB hle
        rw [mem_cover] at hA hB
        exact rounds_inj (le_antisymm hsub (hA.2 B hB.1 hsub))
      rcases le_total J'.2.val J.2.val with h | h
      · exact key J' J hJ'cov hJcov htJ' hJC.2 h
      · exact (key J J' hJcov hJ'cov hJC.2 htJ' h).symm
  · intro J hJ
    rw [mem_cover] at hJ
    exact hJ.1.2.2.2
  · -- counting
    set N := Nat.log 2 T with hNdef
    set sw := (Finset.Icc 2 T).filter (fun s => u s ≠ u (s - 1)) with hsw
    have hswc : sw.card ≤ S := by
      have : switches T u = sw.card := by simp only [switches, hsw]
      omega
    let Ks : ℕ → Finset ℕ := fun h =>
      insert (2 * ((tau - 1) / 2 ^ (h + 1)) + 1) (insert (2 * (n / 2 ^ (h + 1)))
        (sw.biUnion (fun s => {2 * ((s - 1) / 2 ^ (h + 1)), 2 * ((s - 1) / 2 ^ (h + 1)) + 1})))
    have hKs : ∀ h, (Ks h).card ≤ 2 * (S + 1) := by
      intro h
      have h1 : (sw.biUnion (fun s => ({2 * ((s - 1) / 2 ^ (h + 1)),
          2 * ((s - 1) / 2 ^ (h + 1)) + 1} : Finset ℕ))).card ≤ sw.card * 2 := by
        refine (Finset.card_biUnion_le).trans ?_
        rw [Finset.card_eq_sum_ones sw, Finset.sum_mul]
        exact Finset.sum_le_sum (fun s _ => by simpa using Finset.card_le_two)
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_insert_le (2 * (n / 2 ^ (h + 1)))
        (sw.biUnion (fun s => ({2 * ((s - 1) / 2 ^ (h + 1)),
          2 * ((s - 1) / 2 ^ (h + 1)) + 1} : Finset ℕ)))
      omega
    -- every cover element has small scale and index in Ks
    have hscale : ∀ J ∈ cover T tau n u, J.2.val ≤ N := by
      intro J hJ
      rw [mem_cover] at hJ
      apply Nat.le_log_of_pow_le (by norm_num)
      have h1 := hJ.1.1
      simp only [last] at h1
      nlinarith [Nat.zero_le (J.1.val * 2 ^ J.2.val)]
    have hidx : ∀ J ∈ cover T tau n u, J.1.val ∈ Ks J.2.val := by
      rintro ⟨⟨k, hkT0⟩, ⟨h, hhT0⟩⟩ hJ
      have hJ' := hJ
      rw [mem_cover] at hJ'
      obtain ⟨⟨hJT, hJtau, hJn, hJc⟩, hJmax⟩ := hJ'
      show k ∈ Ks h
      have hpow : 0 < 2 ^ h := by positivity
      have hlJ0 : last ((⟨k, hkT0⟩, ⟨h, hhT0⟩) : Dyad T) = (k + 1) * 2 ^ h := rfl
      have hhT : h + 1 < T + 1 := by
        have h2 : 2 ^ h ≤ T := by
          rw [hlJ0] at hJT; nlinarith [Nat.zero_le (k * 2 ^ h)]
        have := Nat.lt_two_pow_self (n := h)
        omega
      have hkT : k / 2 < T + 1 := by omega
      set J : Dyad T := (⟨k, hkT0⟩, ⟨h, hhT0⟩) with hJdef
      let P : Dyad T := (⟨k / 2, hkT⟩, ⟨h + 1, hhT⟩)
      have hP1 : P.1.val = k / 2 := rfl
      have hP2 : P.2.val = h + 1 := rfl
      have hsub : rounds J ⊆ rounds P := by
        intro s hs
        rw [mem_rounds_iff] at hs ⊢
        refine ⟨hs.1, ?_⟩
        rw [hP2, hP1, pow_succ, ← Nat.div_div_eq_div_mul, hs.2]
      have hneq : ¬ rounds P ⊆ rounds J := by
        intro hc
        have := Finset.card_le_card hc
        rw [rounds_card, rounds_card, hP2, pow_succ] at this
        change 2 ^ h * 2 ≤ 2 ^ h at this
        omega
      have hnotcand : ¬ IsCand T tau n u P := fun hc => hneq (hJmax P hc hsub)
      have hmemP : ∀ s, s ∈ rounds P ↔ 1 ≤ s ∧ (s - 1) / 2 ^ (h + 1) = k / 2 := by
        intro s; rw [mem_rounds_iff, hP2, hP1]
      have hfirstP : first P = k / 2 * 2 ^ (h + 1) + 1 := rfl
      have hlastP : last P = (k / 2 + 1) * 2 ^ (h + 1) := rfl
      have hfJ : first J = k * 2 ^ h + 1 := rfl
      have hlJ : last J = (k + 1) * 2 ^ h := rfl
      have hk2 := Nat.div_add_mod k 2
      have hmod := Nat.mod_lt k (by norm_num : 0 < 2)
      have hps : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
      -- expressions for first/last of P in terms of J
      have eP : k / 2 * 2 ^ (h + 1) = (2 * (k / 2)) * 2 ^ h := by rw [hps]; ring
      have eP' : (k / 2 + 1) * 2 ^ (h + 1) = (2 * (k / 2) + 2) * 2 ^ h := by rw [hps]; ring
      simp only [Ks, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton]
      by_cases ha : tau ≤ first P
      · by_cases hb : last P ≤ n
        · -- P not constant: find a switch
          have hPT : last P ≤ T := le_trans hb hnT
          have hnc : ¬ constantOn u P := fun hc => hnotcand ⟨hPT, ha, hb, hc⟩
          simp only [constantOn, not_forall] at hnc
          obtain ⟨s1, hs1, hs1ne⟩ := hnc
          have hex : ∃ s, first P ≤ s ∧ s ≤ last P ∧ u s ≠ u (first P) := by
            simp only [rounds, Finset.mem_Icc] at hs1
            exact ⟨s1, hs1.1, hs1.2, hs1ne⟩
          classical
          let s0 := Nat.find hex
          have hs0 : first P ≤ s0 ∧ s0 ≤ last P ∧ u s0 ≠ u (first P) := Nat.find_spec hex
          have hs0gt : first P < s0 := by
            rcases Nat.lt_or_ge (first P) s0 with h' | h'
            · exact h'
            · exfalso; have : s0 = first P := le_antisymm h' hs0.1
              exact hs0.2.2 (by rw [this])
          have hprev : u (s0 - 1) = u (first P) := by
            by_contra hc
            have := Nat.find_min hex (show s0 - 1 < s0 by omega)
            exact this ⟨by omega, by omega, hc⟩
          have hfP1 : 1 ≤ first P := by rw [hfirstP]; omega
          have hs0sw : s0 ∈ sw := by
            simp only [hsw, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [hprev]; exact hs0.2.2
          have hin : s0 ∈ rounds P := by
            simp only [rounds, Finset.mem_Icc]; omega
          rw [hmemP] at hin
          right; right
          refine ⟨s0, hs0sw, ?_⟩
          rw [hin.2]
          omega
        · -- last P > n : J is left child, n+1 ∈ P
          right; left
          have hkeven : k % 2 = 0 := by
            by_contra hc
            have hk1 : k % 2 = 1 := by omega
            apply hb
            have : last P = last J := by
              rw [hlastP, hlJ, eP']; congr 1; omega
            rw [this]; exact hJn
          have hin : n + 1 ∈ rounds P := by
            simp only [rounds, Finset.mem_Icc]
            constructor
            · have : first P ≤ first J := by
                rw [hfirstP, hfJ, eP]
                have : 2 * (k / 2) ≤ k := by omega
                have := Nat.mul_le_mul_right (2 ^ h) this
                omega
              have : first J ≤ last J := by
                rw [hfJ, hlJ, add_mul, one_mul]; omega
              omega
            · omega
          rw [hmemP] at hin
          simp only [Nat.add_sub_cancel] at hin
          rw [hin.2]; omega
      · -- first P < tau : J is right child
        left
        have hkodd : k % 2 = 1 := by
          by_contra hc
          have hk0 : k % 2 = 0 := by omega
          apply ha
          have : first P = first J := by
            rw [hfirstP, hfJ, eP]; congr 2; omega
          rw [this]; exact hJtau
        have hin : tau ∈ rounds P := by
          simp only [rounds, Finset.mem_Icc]
          constructor
          · omega
          · have : last J ≤ last P := by
              rw [hlastP, hlJ, eP']
              apply Nat.mul_le_mul_right; omega
            have : first J ≤ last J := by
              rw [hfJ, hlJ, add_mul, one_mul]; omega
            omega
        rw [hmemP] at hin
        rw [hin.2]; omega
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun J : Dyad T => J.2.val)
      (s := cover T tau n u) (t := Finset.range (N + 1))
      (by intro J hJ; simp only [Finset.coe_range, Set.mem_Iio]; have := hscale J hJ; omega)
    rw [hfib]
    have hfiber : ∀ h ∈ Finset.range (N + 1),
        ((cover T tau n u).filter (fun J => J.2.val = h)).card ≤ 2 * (S + 1) := by
      intro h _
      refine le_trans ?_ (hKs h)
      apply Finset.card_le_card_of_injOn (fun J : Dyad T => J.1.val)
      · intro J hJ
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hJ
        have := hidx J hJ.1
        rw [hJ.2] at this
        exact this
      · intro J hJ J' hJ' heq
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hJ hJ'
        exact Prod.ext (Fin.ext heq) (Fin.ext (hJ.2.trans hJ'.2.symm))
    refine le_trans (Finset.sum_le_sum hfiber) ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have := log_bound (T := T) (by omega)
    rw [← hNdef] at this
    nlinarith
