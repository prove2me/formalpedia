-- Prove2me | solution 1 for AdessoEoF.theorem_S2_ext
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:44:38.580095+00:00
-- url     : https://prove2.me/submissions/17aad5cb-f485-4efd-94cd-84f35ed69155

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Theorems.hex_11.hex_e8.Thm_AdessoEoF_theorem_S2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open scoped ENNReal
open AdessoEoF Filter Topology

namespace WS2E

lemma negMulLog_div (x N : ℝ) (hN : 0 < N) :
    Real.negMulLog (x / N) = Real.negMulLog x / N + x / N * Real.log N := by
  unfold Real.negMulLog
  rcases eq_or_ne x 0 with h | h
  · subst h; simp
  · rw [Real.log_div h hN.ne']
    field_simp
    ring

lemma partial_le_tsum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hs : Summable f) (K : ℕ) :
    ∑ n ∈ Finset.range K, f n ≤ ∑' n, f n :=
  hs.sum_le_tsum _ (fun n _ => hf n)

/-- From a finite `ℝ≥0∞`-series of `ofReal` of nonnegative terms: summability and the value. -/
lemma ennreal_tsum_facts (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hfin : ∑' n, ENNReal.ofReal (f n) ≠ ⊤) :
    Summable f ∧ ∑' n, ENNReal.ofReal (f n) = ENNReal.ofReal (∑' n, f n) := by
  have hs : Summable f := by
    have h := ENNReal.summable_toReal hfin
    simpa [ENNReal.toReal_ofReal (hf _)] using h
  exact ⟨hs, (ENNReal.ofReal_tsum_of_nonneg hf hs).symm⟩

/-- Bounding an `ℝ≥0∞`-series of `ofReal` terms by bounding all partial sums. -/
lemma tsum_ofReal_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (B : ℝ)
    (h : ∀ K, ∑ n ∈ Finset.range K, f n ≤ B) :
    ∑' n, ENNReal.ofReal (f n) ≤ ENNReal.ofReal B := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro K
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hf n)]
  exact ENNReal.ofReal_le_ofReal (h K)

lemma max_div_pos (x s : ℝ) (hs : 0 < s) : max (x / s) 0 = max x 0 / s := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hs.le), zero_div]
  · rw [max_eq_left h, max_eq_left (div_nonneg h hs.le)]

end WS2E

open WS2E in
theorem solution (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hmono : Antitone c)
    (hnorm : HasSum (fun n => c n ^ 2) 1) (hmom : Summable (fun n : ℕ => (n : ℝ) * c n ^ 2))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ ct : ℕ → ℝ, (∀ n, 0 ≤ ct n) ∧ HasSum (fun n => ct n ^ 2) 1 ∧
      (∀ n, ct (n + 1) ≤ t * ct n) ∧
      seqEntropy (fun n => ct n ^ 2) ≤ seqEntropy (fun n => c n ^ 2) ∧
      dirichletF t ct ≤ defectSum t c := by
  -- partial norms
  set N : ℕ → ℝ := fun M => ∑ n ∈ Finset.range (M + 1), c n ^ 2 with hNdef
  have hc2s : Summable (fun n => c n ^ 2) := hnorm.summable
  have hc00 : 0 < c 0 := by
    rcases eq_or_lt_of_le (hc0 0) with h | h
    · exfalso
      have hz : ∀ n, c n = 0 := fun n => le_antisymm (h ▸ hmono (Nat.zero_le n)) (hc0 n)
      have : HasSum (fun n => c n ^ 2) 0 := by simpa [hz] using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0)
      have := this.unique hnorm
      norm_num at this
    · exact h
  have hNpos : ∀ M, 0 < N M := by
    intro M
    have : c 0 ^ 2 ≤ N M := by
      simp only [hNdef]
      exact Finset.single_le_sum (f := fun n => c n ^ 2) (fun n _ => sq_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos M))
    have := pow_pos hc00 2
    linarith
  have hNle : ∀ M, N M ≤ 1 := by
    intro M
    simp only [hNdef]
    exact sum_le_hasSum _ (fun n _ => sq_nonneg _) hnorm
  have hNlim : Tendsto N atTop (𝓝 1) := by
    have := hnorm.tendsto_sum_nat
    exact this.comp (tendsto_add_atTop_nat 1)
  -- truncations
  set cM : ℕ → ℕ → ℝ := fun M n => if n ≤ M then c n / Real.sqrt (N M) else 0 with hcMdef
  have hcM0 : ∀ M n, 0 ≤ cM M n := by
    intro M n; simp only [hcMdef]; split_ifs
    · exact div_nonneg (hc0 n) (Real.sqrt_nonneg _)
    · exact le_refl 0
  have hcMsq : ∀ M n, n ≤ M → cM M n ^ 2 = c n ^ 2 / N M := by
    intro M n hn
    simp only [hcMdef, if_pos hn]
    rw [div_pow, Real.sq_sqrt (hNpos M).le]
  have hex : ∀ M, ∃ ct : ℕ → ℝ, (∀ n, 0 ≤ ct n) ∧ (∀ n, M < n → ct n = 0) ∧
      ∑ n ∈ Finset.range (M + 1), ct n ^ 2 = 1 ∧
      (∀ n, ct (n + 1) ≤ t * ct n) ∧
      ∑ n ∈ Finset.range (M + 1), Real.negMulLog (ct n ^ 2) ≤
        ∑ n ∈ Finset.range (M + 1), Real.negMulLog (cM M n ^ 2) ∧
      ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (t * ct n - ct (n + 1)) ^ 2 ≤
        ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (max (t * cM M n - cM M (n + 1)) 0) ^ 2 := by
    intro M
    refine (AdessoEoF.theorem_S2 M (cM M) (hcM0 M) ?_ ?_ ?_).1 t ht0 ht1
    · intro n hn
      simp only [hcMdef, if_pos (show n + 1 ≤ M by omega), if_pos (show n ≤ M by omega)]
      exact div_le_div_of_nonneg_right (hmono (Nat.le_succ n)) (Real.sqrt_nonneg _)
    · intro n hn
      simp only [hcMdef, if_neg (show ¬ n ≤ M by omega)]
    · rw [Finset.sum_congr rfl (fun n hn => hcMsq M n (by rw [Finset.mem_range] at hn; omega)),
        ← Finset.sum_div]
      exact div_self (hNpos M).ne'
  choose ctM hctM0 hctMz hctMn hctMd hctMH hctMD using hex
  -- uniform bounds
  have hctM1 : ∀ M, ctM M 0 ≤ 1 := by
    intro M
    have h := hctMn M
    have : ctM M 0 ^ 2 ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun n => ctM M n ^ 2) (fun n _ => sq_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos M))
    nlinarith [hctM0 M 0]
  have hctMb : ∀ M n, ctM M n ≤ t ^ n := by
    intro M n
    induction n with
    | zero => simpa using hctM1 M
    | succ n ih =>
      calc ctM M (n + 1) ≤ t * ctM M n := hctMd M n
        _ ≤ t * t ^ n := by gcongr
        _ = t ^ (n + 1) := by ring
  have htn1 : ∀ n, t ^ n ≤ 1 := fun n => pow_le_one₀ ht0.le ht1.le
  -- compactness
  have hmem : ∀ M, ctM M ∈ Set.univ.pi (fun _ : ℕ => Set.Icc (0 : ℝ) 1) := by
    intro M
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro n
    exact ⟨hctM0 M n, (hctMb M n).trans (htn1 n)⟩
  obtain ⟨ct, hctmem, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi (fun _ : ℕ => isCompact_Icc)).tendsto_subseq hmem
  have hpt : ∀ n, Tendsto (fun k => ctM (φ k) n) atTop (𝓝 (ct n)) := by
    intro n
    exact (tendsto_pi_nhds.mp hlim) n
  have hφlim : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hct0 : ∀ n, 0 ≤ ct n := fun n =>
    ge_of_tendsto' (hpt n) (fun k => hctM0 (φ k) n)
  have hctb : ∀ n, ct n ≤ t ^ n := fun n =>
    le_of_tendsto' (hpt n) (fun k => hctMb (φ k) n)
  have hpow : ∀ n : ℕ, (t ^ 2) ^ n = (t ^ n) ^ 2 := fun n => by rw [← pow_mul, ← pow_mul, mul_comm]
  have hc21 : ∀ n, c n ^ 2 ≤ 1 := fun n => le_hasSum hnorm n (fun m _ => sq_nonneg _)
  have hct21 : ∀ n, ct n ^ 2 ≤ 1 := by
    intro n
    have h1 := (hctb n).trans (htn1 n)
    nlinarith [hct0 n]
  have hctM21 : ∀ M n, ctM M n ^ 2 ≤ 1 := by
    intro M n
    have h1 := (hctMb M n).trans (htn1 n)
    nlinarith [hctM0 M n]
  refine ⟨ct, hct0, ?_, ?_, ?_, ?_⟩
  · -- normalization by dominated convergence
    have hbound : Summable (fun n : ℕ => (t ^ 2) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith)
    have hsq_le : ∀ M n, ‖ctM M n ^ 2‖ ≤ (t ^ 2) ^ n := by
      intro M n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hpow]
      exact pow_le_pow_left₀ (hctM0 M n) (hctMb M n) 2
    have htsumM : ∀ M, ∑' n, ctM M n ^ 2 = 1 := by
      intro M
      rw [tsum_eq_sum (s := Finset.range (M + 1))]
      · exact hctMn M
      · intro n hn
        rw [Finset.mem_range] at hn
        rw [hctMz M n (by omega)]; ring
    have hT := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun k n => ctM (φ k) n ^ 2) (g := fun n => ct n ^ 2) hbound
      (fun n => (hpt n).pow 2) (Eventually.of_forall fun k n => hsq_le (φ k) n)
    simp only [htsumM] at hT
    have h1 : ∑' n, ct n ^ 2 = 1 := tendsto_nhds_unique hT tendsto_const_nhds
    have hs : Summable (fun n => ct n ^ 2) :=
      hbound.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
        rw [hpow]; exact pow_le_pow_left₀ (hct0 n) (hctb n) 2)
    rw [← h1]; exact hs.hasSum
  · intro n
    exact le_of_tendsto_of_tendsto' (hpt (n + 1)) ((hpt n).const_mul t) (fun k => hctMd (φ k) n)
  · -- entropy
    by_cases hE : seqEntropy (fun n => c n ^ 2) = ⊤
    · rw [hE]; exact le_top
    · have hφc : ∀ n, 0 ≤ Real.negMulLog (c n ^ 2) :=
        fun n => Real.negMulLog_nonneg (sq_nonneg _) (hc21 n)
      obtain ⟨hsE, hvE⟩ := ennreal_tsum_facts (fun n => Real.negMulLog (c n ^ 2)) hφc hE
      unfold seqEntropy
      rw [hvE]
      set H := ∑' n, Real.negMulLog (c n ^ 2) with hHdef
      apply tsum_ofReal_le _ (fun n => Real.negMulLog_nonneg (sq_nonneg _) (hct21 n)) H
      intro K
      have hlimK : Tendsto (fun k => ∑ n ∈ Finset.range K, Real.negMulLog (ctM (φ k) n ^ 2))
          atTop (𝓝 (∑ n ∈ Finset.range K, Real.negMulLog (ct n ^ 2))) :=
        tendsto_finsetSum _ (fun n _ =>
          (Real.continuous_negMulLog.tendsto _).comp ((hpt n).pow 2))
      have hbndK : ∀ᶠ k in atTop,
          ∑ n ∈ Finset.range K, Real.negMulLog (ctM (φ k) n ^ 2) ≤ H / N (φ k) := by
        filter_upwards [hφlim.eventually_ge_atTop K] with k hk
        have hsplit : ∑ n ∈ Finset.range (φ k + 1), Real.negMulLog (cM (φ k) n ^ 2) =
            (∑ n ∈ Finset.range (φ k + 1), Real.negMulLog (c n ^ 2)) / N (φ k) +
              Real.log (N (φ k)) := by
          rw [Finset.sum_congr rfl (fun n hn => by
            rw [hcMsq (φ k) n (by rw [Finset.mem_range] at hn; omega),
              negMulLog_div _ _ (hNpos (φ k))])]
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div]
          have : (∑ n ∈ Finset.range (φ k + 1), c n ^ 2) = N (φ k) := rfl
          rw [this, div_self (hNpos (φ k)).ne', one_mul]
        have hlog : Real.log (N (φ k)) ≤ 0 := Real.log_nonpos (hNpos (φ k)).le (hNle (φ k))
        have hpart : ∑ n ∈ Finset.range (φ k + 1), Real.negMulLog (c n ^ 2) ≤ H :=
          partial_le_tsum _ hφc hsE _
        have hdiv := div_le_div_of_nonneg_right hpart (hNpos (φ k)).le
        calc ∑ n ∈ Finset.range K, Real.negMulLog (ctM (φ k) n ^ 2)
            ≤ ∑ n ∈ Finset.range (φ k + 1), Real.negMulLog (ctM (φ k) n ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                (fun n _ _ => Real.negMulLog_nonneg (sq_nonneg _) (hctM21 (φ k) n))
          _ ≤ ∑ n ∈ Finset.range (φ k + 1), Real.negMulLog (cM (φ k) n ^ 2) := hctMH (φ k)
          _ ≤ H / N (φ k) := by rw [hsplit]; linarith
      have hlimR : Tendsto (fun k => H / N (φ k)) atTop (𝓝 (H / 1)) :=
        tendsto_const_nhds.div (hNlim.comp hφlim) one_ne_zero
      rw [div_one] at hlimR
      exact le_of_tendsto_of_tendsto hlimK hlimR hbndK
  · -- Dirichlet
    by_cases hD : defectSum t c = ⊤
    · rw [hD]; exact le_top
    · have hdc : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2 :=
        fun n => by positivity
      obtain ⟨hsD, hvD⟩ := ennreal_tsum_facts
        (fun n : ℕ => ((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2) hdc hD
      unfold dirichletF defectSum
      rw [hvD]
      set D := ∑' n : ℕ, ((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2 with hDdef
      apply tsum_ofReal_le _ (fun n => by positivity) D
      intro K
      have hlimK : Tendsto (fun k => ∑ n ∈ Finset.range K,
          ((n : ℝ) + 1) * (t * ctM (φ k) n - ctM (φ k) (n + 1)) ^ 2) atTop
          (𝓝 (∑ n ∈ Finset.range K, ((n : ℝ) + 1) * (t * ct n - ct (n + 1)) ^ 2)) :=
        tendsto_finsetSum _ (fun n _ =>
          ((((hpt n).const_mul t).sub (hpt (n + 1))).pow 2).const_mul _)
      have hMc : Tendsto (fun M : ℕ => ((M : ℝ) + 1) * c M ^ 2) atTop (𝓝 0) := by
        have h1 := hmom.tendsto_atTop_zero
        have h2 := hc2s.tendsto_atTop_zero
        have h3 := h1.add h2
        rw [add_zero] at h3
        exact h3.congr (fun M => by ring)
      have hbndK : ∀ᶠ k in atTop, ∑ n ∈ Finset.range K,
          ((n : ℝ) + 1) * (t * ctM (φ k) n - ctM (φ k) (n + 1)) ^ 2 ≤
            (D + ((φ k : ℕ) + 1 : ℝ) * c (φ k) ^ 2) / N (φ k) := by
        filter_upwards [hφlim.eventually_ge_atTop K] with k hk
        set M := φ k with hMdef
        have hsN : 0 < Real.sqrt (N M) := Real.sqrt_pos.mpr (hNpos M)
        have hterm : ∀ n, n < M → ((n : ℝ) + 1) * (max (t * cM M n - cM M (n + 1)) 0) ^ 2 =
            ((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2 / N M := by
          intro n hn
          simp only [hcMdef, if_pos (show n ≤ M by omega), if_pos (show n + 1 ≤ M by omega)]
          have e1 : t * (c n / Real.sqrt (N M)) - c (n + 1) / Real.sqrt (N M) =
              (t * c n - c (n + 1)) / Real.sqrt (N M) := by ring
          rw [e1, max_div_pos _ _ hsN, div_pow, Real.sq_sqrt (hNpos M).le]
          ring
        have hlast : ((M : ℝ) + 1) * (max (t * cM M M - cM M (M + 1)) 0) ^ 2 ≤
            ((M : ℝ) + 1) * c M ^ 2 / N M := by
          simp only [hcMdef, if_pos (le_refl M), if_neg (show ¬ (M + 1 ≤ M) by omega), sub_zero]
          have hx : 0 ≤ t * (c M / Real.sqrt (N M)) := by have := hc0 M; positivity
          rw [max_eq_left hx, mul_pow, div_pow, Real.sq_sqrt (hNpos M).le]
          have ht2 : t ^ 2 ≤ 1 := by nlinarith
          have : 0 ≤ c M ^ 2 / N M := div_nonneg (sq_nonneg _) (hNpos M).le
          calc ((M : ℝ) + 1) * (t ^ 2 * (c M ^ 2 / N M))
              ≤ ((M : ℝ) + 1) * (1 * (c M ^ 2 / N M)) := by gcongr
            _ = ((M : ℝ) + 1) * c M ^ 2 / N M := by ring
        have hpart : ∑ n ∈ Finset.range M, ((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2 ≤ D :=
          partial_le_tsum _ hdc hsD M
        have hdiv := div_le_div_of_nonneg_right hpart (hNpos M).le
        calc ∑ n ∈ Finset.range K, ((n : ℝ) + 1) * (t * ctM M n - ctM M (n + 1)) ^ 2
            ≤ ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (t * ctM M n - ctM M (n + 1)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                (fun n _ _ => by positivity)
          _ ≤ ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (max (t * cM M n - cM M (n + 1)) 0) ^ 2 :=
              hctMD M
          _ = (∑ n ∈ Finset.range M, ((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2) / N M +
                ((M : ℝ) + 1) * (max (t * cM M M - cM M (M + 1)) 0) ^ 2 := by
              rw [Finset.sum_range_succ, Finset.sum_div]
              congr 1
              exact Finset.sum_congr rfl (fun n hn => hterm n (Finset.mem_range.mp hn))
          _ ≤ D / N M + ((M : ℝ) + 1) * c M ^ 2 / N M := add_le_add hdiv hlast
          _ = (D + ((M : ℕ) + 1 : ℝ) * c M ^ 2) / N M := by ring
      have hlimR : Tendsto (fun k => (D + ((φ k : ℕ) + 1 : ℝ) * c (φ k) ^ 2) / N (φ k)) atTop
          (𝓝 ((D + 0) / 1)) :=
        (tendsto_const_nhds.add (hMc.comp hφlim)).div (hNlim.comp hφlim) one_ne_zero
      rw [add_zero, div_one] at hlimR
      exact le_of_tendsto_of_tendsto hlimK hlimR hbndK
