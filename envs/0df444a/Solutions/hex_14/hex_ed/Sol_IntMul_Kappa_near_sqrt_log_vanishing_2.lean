-- Prove2me | solution 2 for IntMul.Kappa.near_sqrt_log_vanishing
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-02T16:35:19.284204+00:00
-- url     : https://prove2.me/submissions/b4f5a4c8-485e-4b35-aaf1-895d1d8b9962
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_cd.hex_fc.Thm_IntMul_Kappa_uniform_multiplier_sequence

open IntMul
open IntMul.Kappa

private lemma multipliesAt_mono (M : MultitapeTM) (n : ℕ) {T T' : ℝ}
    (hTT : T ≤ T') (hm : MultipliesAt M n T) : MultipliesAt M n T' := by
  intro x y hx hy
  rcases hm x y hx hy with ⟨t, ht, hhalt⟩
  exact ⟨t, ht.trans hTT, hhalt⟩

theorem solution :
    ∃ (M : MultitapeTM) (δ : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) ∧
      Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        MultipliesAt M n
          ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n))) := by
  rcases uniform_multiplier_sequence with ⟨M, hMok, hseq⟩
  have hseq' : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      MultipliesAt M n (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (max 1 j + 2))) := by
    intro j
    exact hseq (max 1 j) (le_max_left 1 j)
  choose C hCpos hEv using hseq'
  have hNex : ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      MultipliesAt M n (C j * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (max 1 j + 2))) := by
    intro j
    exact Filter.eventually_atTop.1 (hEv j)
  choose N hN using hNex
  have hN'ex : ∀ j : ℕ, ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n →
      C j ≤ (1 + Real.log (n : ℝ)) ^ (1 / ((max 1 j + 2 : ℕ) : ℝ)) := by
    intro j
    have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hbase : Filter.Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_const_nhds.add_atTop hlog
    have hpos : (0 : ℝ) < 1 / ((max 1 j + 2 : ℕ) : ℝ) := by positivity
    have htend : Filter.Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) ^ (1 / ((max 1 j + 2 : ℕ) : ℝ)))
        Filter.atTop Filter.atTop := (tendsto_rpow_atTop hpos).comp hbase
    exact Filter.eventually_atTop.1 (htend.eventually_ge_atTop (C j))
  choose N' hN' using hN'ex
  let P : ℕ → ℕ → Prop := fun n j => max (N j) (N' j) ≤ n
  let jact : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  let δ : ℕ → ℝ := fun n => 2 / ((jact n + 2 : ℕ) : ℝ)
  have hjact_ge (j n : ℕ) (hjn : j ≤ n) (hP : P n j) : j ≤ jact n := by
    dsimp [jact]
    by_contra hnot
    have hlt : Nat.findGreatest (P n) n < j := by omega
    exact (Nat.findGreatest_is_greatest hlt hjn) hP
  refine ⟨M, δ, hMok, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, (2 : ℝ) / ((J + 2 : ℕ) : ℝ) < ε := by
      obtain ⟨J, hJ⟩ := exists_nat_gt (2 / ε)
      refine ⟨J, ?_⟩
      have hJ' : (2 / ε : ℝ) < (J : ℝ) := by exact_mod_cast hJ
      have hlt : 2 / ε < (J : ℝ) + 2 := by linarith
      have hmul : 2 < ε * ((J : ℝ) + 2) := by
        have h := mul_lt_mul_of_pos_left hlt hε
        have hεne : ε ≠ 0 := ne_of_gt hε
        field_simp [hεne] at h
        exact h
      have hJpos : (0 : ℝ) < ((J + 2 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hJpos]
      simpa [Nat.cast_add, Nat.cast_ofNat] using hmul
    refine ⟨max (max (N J) (N' J)) J, ?_⟩
    intro n hn
    have hJN : P n J := le_trans (le_max_left _ _) hn
    have hJn : J ≤ n := le_trans (le_max_right _ _) hn
    have hjge : J ≤ jact n := hjact_ge J n hJn hJN
    have hd_nonneg : (0 : ℝ) ≤ δ n := by dsimp [δ]; positivity
    have hd_le : δ n ≤ 2 / ((J + 2 : ℕ) : ℝ) := by
      dsimp [δ]
      apply div_le_div_of_nonneg_left (by norm_num)
      · positivity
      · exact_mod_cast (Nat.add_le_add_right hjge 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nonneg]
    exact lt_of_le_of_lt hd_le hJ
  · let L := max (max (N 1) (N' 1)) 1
    filter_upwards [Filter.eventually_ge_atTop L] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hP1 : P n 1 := le_trans (le_max_left _ _) hn
    have hjge : 1 ≤ jact n := hjact_ge 1 n hn1 hP1
    let j := jact n
    have hjne : j ≠ 0 := by omega
    have hmax1j : max 1 j = j := max_eq_right hjge
    have hjP : P n j := (Nat.findGreatest_eq_iff.1 rfl).2.1 hjne
    have hNj : N j ≤ n := le_trans (le_max_left _ _) hjP
    have hN'j : N' j ≤ n := le_trans (le_max_right _ _) hjP
    have hCj : C j ≤ (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ)) := by
      simpa [hmax1j] using hN' j n hN'j
    have hb : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have := Real.log_nonneg hnreal
      linarith
    have hbpos : (0 : ℝ) < 1 + Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hb
    have hstep : C j * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (j + 2)) ≤
        (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + 2 / ((j + 2 : ℕ) : ℝ)) := by
      have hpowadd : (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (j + 2)) =
          (1 + Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hbpos]
        congr 1
        norm_num
      rw [hpowadd]
      have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hmul2 : C j * (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ)) ≤
          (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ)) * (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hCj (Real.rpow_nonneg (le_of_lt hbpos) _)
      calc
        C j * (n : ℝ) * ((1 + Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ)))
            = (n : ℝ) * (1 + Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (C j * (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ))) := by ring
        _ ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * ((1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ)) * (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hmul2 (mul_nonneg hnnonneg (Real.rpow_nonneg (le_of_lt hbpos) _))
        _ = (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + 2 / ((j + 2 : ℕ) : ℝ)) := by
          have htwo : (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ)) *
              (1 + Real.log (n : ℝ)) ^ (1 / ((j + 2 : ℕ) : ℝ)) =
              (1 + Real.log (n : ℝ)) ^ (2 / ((j + 2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hbpos]
            congr 1
            ring
          rw [htwo]
          rw [mul_assoc, ← Real.rpow_add hbpos]
    have hδ : δ n = 2 / ((j + 2 : ℕ) : ℝ) := by rfl
    rw [hδ]
    apply multipliesAt_mono M n hstep
    simpa [hmax1j] using hN j n hNj
