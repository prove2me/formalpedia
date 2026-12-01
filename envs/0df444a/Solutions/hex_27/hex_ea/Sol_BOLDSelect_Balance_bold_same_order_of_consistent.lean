-- Prove2me | solution 1 for BOLDSelect.Balance.bold_same_order_of_consistent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:39:52.545376+00:00
-- url     : https://prove2.me/submissions/f69db6af-e279-4e5b-b056-8fd862301cc9

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_10.hex_ad.Thm_BOLDSelect_Balance_sampleMean_mem
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ac.hex_94.Thm_BOLDSelect_Balance_argmaxSet_eventually_singleton
import Theorems.hex_3c.hex_bb.Thm_BOLDSelect_Balance_sampleCount_le_of_le_at_samples
import Theorems.hex_38.hex_bb.Thm_BOLDSelect_Balance_balanceTerm_gt_one_of_ratio
import Theorems.hex_93.hex_69.Thm_BOLDSelect_Balance_balanceTerm_le_of_ratio
import Theorems.hex_28.hex_33.Thm_BOLDSelect_Balance_gammaRate_ge_min
import Theorems.hex_fd.hex_88.Thm_BOLDSelect_Balance_gammaRate_le_mul_count

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ x y : Fin M,
      limsup (fun n => (sampleCount xs n x : ℝ≥0∞) / (sampleCount xs n y : ℝ≥0∞)) atTop < ⊤ := by
  classical
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hNdef
  set θ : ℕ → Fin M → ℝ := fun n => sampleMean θ0 w xs n with hθdef
  have hchoice : ∀ n, BOLDChoice Fam (N n) (θ n) (xs n) := hxs
  have hθΘ : ∀ n x, θ n x ∈ Θ x := fun n x =>
    sampleMean_mem θ0 w xs x (Θ x) (hΘ.1 x).2.1 (hθ0 x) (hwΘ x) n
  have hμH : ∀ x, μ x ∈ Ioo (a x) (b x) := fun x => (hH x).2
  have hlim : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)) := fun x =>
    sampleMean_tendsto θ0 w xs x (μ x) (hLLN x) (hcons x)
  have hmono : ∀ x, Monotone (fun n => (N n x : ℝ)) := by
    intro x m n hmn
    simp only [N]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))
  have hpos : ∀ᶠ n in atTop, ∀ z, 0 < N n z := by
    rw [eventually_all]
    intro z
    exact (hcons z).eventually_gt_atTop 0
  haveI : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  obtain ⟨s0, -, hs0⟩ := Finset.univ.exists_max_image μ Finset.univ_nonempty
  have hs0' : ∀ y, y ≠ s0 → μ y < μ s0 := fun y hy =>
    lt_of_le_of_ne (hs0 y (Finset.mem_univ _)) (fun h => hy (hμ h))
  have harg := argmaxSet_eventually_singleton θ μ hlim s0 hs0'
  -- BOLD facts with `s0` the unique current best
  have hsub : ∀ᶠ n in atTop, xs n ≠ s0 → ¬ 1 < balanceSum Fam (N n) (θ n) s0 ∧
      ∀ x, x ≠ s0 → gammaRate Fam (N n) (θ n) s0 (xs n) ≤ gammaRate Fam (N n) (θ n) s0 x := by
    filter_upwards [harg] with n hn hne
    have h := (hchoice n).2 s0 hn
    have h1 : ¬ 1 < balanceSum Fam (N n) (θ n) s0 := fun hb => hne (h.1 hb)
    exact ⟨h1, (h.2 h1).2⟩
  have hopt : ∀ᶠ n in atTop, xs n = s0 → 1 < balanceSum Fam (N n) (θ n) s0 := by
    filter_upwards [harg] with n hn heq
    by_contra hb
    exact (((hchoice n).2 s0 hn).2 hb).1 heq
  have hterm_le : ∀ n (x' : Fin M), x' ≠ s0 →
      rateE Fam s0 (root Fam (N n) (θ n) s0 x') (θ n s0) /
          rateE Fam x' (root Fam (N n) (θ n) s0 x') (θ n x') ≤
        balanceSum Fam (N n) (θ n) s0 := by
    intro n x' hx'
    unfold balanceSum
    exact Finset.single_le_sum
      (f := fun x => rateE Fam s0 (root Fam (N n) (θ n) s0 x) (θ n s0) /
        rateE Fam x (root Fam (N n) (θ n) s0 x) (θ n x))
      (fun _ _ => zero_le) (Finset.mem_erase.2 ⟨hx', Finset.mem_univ _⟩)
  -- from a bound at the sampling times of `x` to a bound at all times
  have prop : ∀ x y (K : ℝ), 0 ≤ K →
      (∀ᶠ n in atTop, xs n = x → (N n x : ℝ) ≤ K * N n y) →
      ∃ C : ℝ, ∀ᶠ n in atTop, (N n x : ℝ) ≤ C * N n y := by
    intro x y K hK h
    obtain ⟨n1, hn1⟩ := eventually_atTop.1 (h.and hpos)
    have hg : Monotone (fun n => K * (N n y : ℝ)) := fun m n hmn =>
      mul_le_mul_of_nonneg_left (hmono y hmn) hK
    have hb := sampleCount_le_of_le_at_samples xs x _ hg n1 (fun n hn hx => (hn1 n hn).1 hx)
    refine ⟨N n1 x + K + 1, eventually_atTop.2 ⟨n1, fun n hn => ?_⟩⟩
    have h1 : (N n x : ℝ) ≤ max (N n1 x : ℝ) (K * N n y + 1) := hb n hn
    have hy : (1 : ℝ) ≤ N n y := by exact_mod_cast (hn1 n hn).2 y
    have h0 : (0 : ℝ) ≤ N n1 x := Nat.cast_nonneg _
    rcases le_total (N n1 x : ℝ) (K * N n y + 1) with hm | hm
    · rw [max_eq_right hm] at h1; nlinarith
    · rw [max_eq_left hm] at h1; nlinarith
  -- Step A: suboptimal vs best
  have stepA : ∀ y, y ≠ s0 → ∃ C : ℝ, ∀ᶠ n in atTop, (N n y : ℝ) ≤ C * N n s0 := by
    intro y hy
    obtain ⟨L, hL, hT⟩ := balanceTerm_gt_one_of_ratio Fam hFam μ Θ a b hΘ hA1 hA2 N θ s0 y
      (hs0' y hy).ne' (hμH s0) (hμH y) hθΘ (hlim s0) (hlim y)
    refine prop y s0 L hL.le ?_
    filter_upwards [hT, hsub, hpos] with n hn hs hp hxy
    by_contra hc
    push Not at hc
    have h1 := hn hc.le (hp y)
    have h2 := hterm_le n y hy
    exact (hs (hxy ▸ hy)).1 (lt_of_lt_of_le h1 h2)
  -- Step B: suboptimal vs suboptimal
  have stepB : ∀ y x, y ≠ s0 → x ≠ s0 → ∃ C : ℝ, ∀ᶠ n in atTop, (N n y : ℝ) ≤ C * N n x := by
    intro y x hy hx
    obtain ⟨Cy, hCy⟩ := stepA y hy
    obtain ⟨c, hc, hlow⟩ := gammaRate_ge_min Fam μ a b hA1 N θ s0 y (hs0' y hy).ne' (hμH s0)
      (hμH y) (hlim s0) (hlim y)
    obtain ⟨Cx, hCx0, hup⟩ := gammaRate_le_mul_count Fam hFam μ Θ a b hΘ hA2 N θ s0 x (hμH s0)
      (hμH x) hθΘ (hlim s0) (hlim x)
    set Cy' := max Cy 1
    refine prop y x (Cx * Cy' / c) (by positivity) ?_
    filter_upwards [hCy, hlow, hup, hsub, hpos] with n h1 h2 h3 hs hp hxy
    have hΓ := (hs (hxy ▸ hy)).2 x hx
    rw [hxy] at hΓ
    have hE : ENNReal.ofReal (c * (min (N n s0) (N n y) : ℕ)) ≤
        ENNReal.ofReal ((N n x : ℝ) * Cx) := by
      rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
      exact h2.trans (hΓ.trans h3)
    have hR := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hE
    have hmin : (N n y : ℝ) / Cy' ≤ (min (N n s0) (N n y) : ℕ) := by
      have hCy'1 : (1 : ℝ) ≤ Cy' := le_max_right _ _
      rw [div_le_iff₀ (by linarith)]
      rcases le_total (N n s0) (N n y) with hm | hm
      · rw [min_eq_left hm]
        have : (N n y : ℝ) ≤ Cy * N n s0 := h1
        nlinarith [le_max_left Cy 1, (Nat.cast_nonneg (N n s0) : (0 : ℝ) ≤ N n s0)]
      · rw [min_eq_right hm]
        nlinarith [(Nat.cast_nonneg (N n y) : (0 : ℝ) ≤ N n y)]
    have hCy'pos : 0 < Cy' := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [div_le_iff₀ hCy'pos] at hmin
    rw [show Cx * Cy' / c * (N n x : ℝ) = (N n x * Cx) * Cy' / c by ring, le_div_iff₀ hc]
    nlinarith
  -- Step C: best vs suboptimal
  have stepC : ∀ x, x ≠ s0 → ∃ C : ℝ, ∀ᶠ n in atTop, (N n s0 : ℝ) ≤ C * N n x := by
    intro x hx
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hLy : ∀ y, ∃ L : ℝ, 0 < L ∧ (y ≠ s0 → ∀ᶠ n in atTop, L * N n y ≤ N n s0 →
        0 < N n s0 → rateE Fam s0 (root Fam (N n) (θ n) s0 y) (θ n s0) /
          rateE Fam y (root Fam (N n) (θ n) s0 y) (θ n y) ≤ ENNReal.ofReal (1 / M)) := by
      intro y
      by_cases hy : y = s0
      · exact ⟨1, one_pos, fun h => absurd hy h⟩
      · obtain ⟨L, hL, h⟩ := balanceTerm_le_of_ratio Fam hFam μ Θ a b hΘ hA1 hA2 N θ s0 y
          (hs0' y hy).ne' (hμH s0) (hμH y) hθΘ (hlim s0) (hlim y) (1 / M) (by positivity)
        exact ⟨L, hL, fun _ => h⟩
    choose L hL hLev using hLy
    have hCy : ∀ y, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, y ≠ s0 → (N n y : ℝ) ≤ C * N n x := by
      intro y
      by_cases hy : y = s0
      · exact ⟨0, le_rfl, Eventually.of_forall fun n h => absurd hy h⟩
      · by_cases hyx : y = x
        · exact ⟨1, zero_le_one, Eventually.of_forall fun n _ => by rw [hyx, one_mul]⟩
        · obtain ⟨C, hC⟩ := stepB y x hy hx
          refine ⟨|C|, abs_nonneg _, ?_⟩
          filter_upwards [hC] with n hn _
          exact hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _))
    choose C hC0 hCev using hCy
    set Ls := ∑ y, L y
    set Cs := ∑ y, C y
    have hLs : ∀ y, L y ≤ Ls := fun y =>
      Finset.single_le_sum (fun i _ => (hL i).le) (Finset.mem_univ y)
    have hCs : ∀ y, C y ≤ Cs := fun y =>
      Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ y)
    have hLs0 : 0 ≤ Ls := Finset.sum_nonneg fun i _ => (hL i).le
    have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun i _ => hC0 i
    refine prop s0 x (Ls * Cs) (by positivity) ?_
    have hall1 : ∀ᶠ n in atTop, ∀ y, y ≠ s0 → L y * N n y ≤ N n s0 → 0 < N n s0 →
        rateE Fam s0 (root Fam (N n) (θ n) s0 y) (θ n s0) /
          rateE Fam y (root Fam (N n) (θ n) s0 y) (θ n y) ≤ ENNReal.ofReal (1 / M) := by
      rw [eventually_all]
      intro y
      by_cases hy : y = s0
      · exact Eventually.of_forall fun n h => absurd hy h
      · filter_upwards [hLev y hy] with n hn _ using hn
    have hall2 : ∀ᶠ n in atTop, ∀ y, y ≠ s0 → (N n y : ℝ) ≤ C y * N n x := by
      rw [eventually_all]
      intro y
      filter_upwards [hCev y] with n hn using hn
    filter_upwards [hall1, hall2, hopt, hpos] with n h1 h2 ho hp hxs0
    have hbal := ho hxs0
    -- some suboptimal `y` has `N_{s0} < L_y N_y`
    by_contra hcon
    push Not at hcon
    have hsmall : ∀ y ∈ Finset.univ.erase s0,
        rateE Fam s0 (root Fam (N n) (θ n) s0 y) (θ n s0) /
          rateE Fam y (root Fam (N n) (θ n) s0 y) (θ n y) ≤ ENNReal.ofReal (1 / M) := by
      intro y hy
      have hy0 := (Finset.mem_erase.1 hy).1
      refine h1 y hy0 ?_ (hp s0)
      -- L_y N_y ≤ Ls Cs N_x < N_{s0}
      have e1 := h2 y hy0
      have e2 : L y * N n y ≤ Ls * (C y * N n x) :=
        mul_le_mul (hLs y) e1 (Nat.cast_nonneg _) hLs0
      have e3 : Ls * (C y * N n x) ≤ Ls * Cs * N n x := by
        rw [← mul_assoc, mul_comm Ls (C y), mul_comm Ls Cs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCs y) hLs0)
          (Nat.cast_nonneg _)
      linarith
    have hsum : balanceSum Fam (N n) (θ n) s0 ≤ ((M - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / M) := by
      unfold balanceSum
      calc _ ≤ ∑ y ∈ Finset.univ.erase s0, ENNReal.ofReal (1 / M) := Finset.sum_le_sum hsmall
        _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
    have hlt1 : ((M - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / M) < 1 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_lt_one]
      have : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this, ← div_eq_mul_one_div, div_lt_one hM0]
      linarith
    exact absurd (lt_of_lt_of_le hbal (hsum.trans hlt1.le)) (lt_irrefl _)
  -- conclusion
  have key : ∀ x y, ∃ C : ℝ, ∀ᶠ n in atTop, (N n x : ℝ) ≤ C * N n y := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨1, Eventually.of_forall fun n => by rw [hxy, one_mul]⟩
    by_cases hx : x = s0
    · rw [hx]; exact stepC y (fun h => hxy (hx.trans h.symm))
    by_cases hy : y = s0
    · rw [hy]; exact stepA x hx
    · exact stepB x y hx hy
  intro x y
  obtain ⟨C, hC⟩ := key x y
  refine lt_of_le_of_lt (limsup_le_of_le (a := ENNReal.ofReal C) (by isBoundedDefault) ?_)
    ENNReal.ofReal_lt_top
  filter_upwards [hC, hpos] with n hn hp
  have hy0 : (sampleCount xs n y : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hp y).ne'
  rw [ENNReal.div_le_iff hy0 (ENNReal.natCast_ne_top _)]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (sampleCount xs n y),
    ← ENNReal.ofReal_mul']
  · exact ENNReal.ofReal_le_ofReal hn
  · exact Nat.cast_nonneg _

