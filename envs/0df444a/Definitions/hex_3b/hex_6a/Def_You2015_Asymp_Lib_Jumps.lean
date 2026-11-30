-- Prove2me | Definitions.hex_3b.hex_6a.Def_You2015_Asymp_Lib_Jumps
-- name    : You2015_Asymp_Lib_Jumps
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:39:15.635056+00:00
-- url     : https://prove2.me/theorems/3b6ab24c-8663-5db4-a041-59972a040a1c
-- title:
--   Support library for You et al. (2015): Markov chain grid estimates
-- statement:
--   Estimates for a right-continuous Markov chain $r(t)$ on a finite state space $S$ with generator $\Gamma$, used in the stability analysis of You, Liu, Lu, Mao and Qiu (2015):
--
--   1. the transition matrix satisfies $\big\|e^{\Delta\Gamma}-I-\Delta\Gamma\big\|\le C\Delta^2$ for $0\le\Delta\le 1$, with $C=\|\Gamma\|^2e^{\|\Gamma\|}$;
--   2. the Markov property at a fixed time: for bounded $\mathcal F_s$-measurable $Y$, $\mathbb E[Y\,\mathbf 1\{r(t)=j\}]=\mathbb E[Y\,(e^{(t-s)\Gamma})_{r(s)j}]$;
--   3. the number of changes of $r$ along the dyadic grid $\{kT/2^n\}$ is monotone in $n$, has expectation bounded uniformly in $n$, and is almost surely bounded in $n$;
--   4. the dyadic left-grid value $r(\lfloor v2^n/T\rfloor T/2^n)$ differs from $r(v)$ only on a set of $(v,\omega)$ whose measure tends to $0$.
--
--   These estimates control the switching contribution when a Dynkin-type formula is derived by dyadic telescoping.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_3b.hex_bb.Def_You2015_Asymp_Lib_Base
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Nat
namespace You2015.Asymp.Lib
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
section Jumps
variable {m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
  {P : Measure Ω} [IsProbabilityMeasure P]
theorem jmp_exp_bound {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h2 := (hasSum_nat_add_iff' 2).mpr h
  have hs : ∑ i ∈ Finset.range 2, ((i ! : ℝ)⁻¹ • x ^ i) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hs] at h2
  have hg : HasSum (fun n : ℕ => ‖x‖ ^ 2 * (‖x‖ ^ n / n !)) (‖x‖ ^ 2 * Real.exp ‖x‖) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖x‖
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  have hb : ∀ n : ℕ, ‖((n + 2) ! : ℝ)⁻¹ • x ^ (n + 2)‖ ≤ ‖x‖ ^ 2 * (‖x‖ ^ n / n !) := by
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp : ‖x ^ (n + 2)‖ ≤ ‖x‖ ^ (n + 2) := norm_pow_le' x (by omega)
    have hf : (n ! : ℝ) ≤ (n + 2) ! := by exact_mod_cast Nat.factorial_le (by omega)
    have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    calc ((n + 2) ! : ℝ)⁻¹ * ‖x ^ (n + 2)‖ ≤ ((n + 2) ! : ℝ)⁻¹ * ‖x‖ ^ (n + 2) := by gcongr
      _ ≤ (n ! : ℝ)⁻¹ * ‖x‖ ^ (n + 2) := by gcongr
      _ = ‖x‖ ^ 2 * (‖x‖ ^ n / n !) := by rw [pow_add]; ring
  have := tsum_of_norm_bounded hg hb
  rw [h2.tsum_eq] at this
  simpa [sub_sub] using this
open scoped Matrix.Norms.Operator in
theorem jmp_entry_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : |A i j| ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ j', ‖A i j'‖₊ :=
    Finset.single_le_sum (f := fun j' => ‖A i j'‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
  have h2 : ∑ j', ‖A i j'‖₊ ≤ Finset.univ.sup fun i => ∑ j', ‖A i j'‖₊ :=
    Finset.le_sup (f := fun i => ∑ j', ‖A i j'‖₊) (Finset.mem_univ i)
  have := h1.trans h2
  rw [← Real.norm_eq_abs, ← coe_nnnorm]
  exact_mod_cast this
theorem expm_approx (hΓ : IsGenerator Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 → ∀ i j : Fin N,
      |NormedSpace.exp (Δ • Γ) i j - (if i = j then 1 else 0) - Δ * Γ i j| ≤ C * Δ ^ 2 := by
  open scoped Matrix.Norms.Operator in
  refine ⟨‖Γ‖ ^ 2 * Real.exp ‖Γ‖, by positivity, fun Δ h0 h1 i j => ?_⟩
  have hE := jmp_exp_bound (Δ • Γ)
  have hn : ‖Δ • Γ‖ ≤ Δ * ‖Γ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  have hn' : ‖Δ • Γ‖ ≤ ‖Γ‖ := hn.trans (by nlinarith [norm_nonneg Γ])
  have he := jmp_entry_le (NormedSpace.exp (Δ • Γ) - 1 - Δ • Γ) i j
  have heq : (NormedSpace.exp (Δ • Γ) - 1 - Δ • Γ) i j
      = NormedSpace.exp (Δ • Γ) i j - (if i = j then 1 else 0) - Δ * Γ i j := by
    simp [Matrix.one_apply]
  rw [heq] at he
  refine he.trans (hE.trans ?_)
  calc ‖Δ • Γ‖ ^ 2 * Real.exp ‖Δ • Γ‖ ≤ (Δ * ‖Γ‖) ^ 2 * Real.exp ‖Γ‖ := by
        gcongr
    _ = ‖Γ‖ ^ 2 * Real.exp ‖Γ‖ * Δ ^ 2 := by ring
theorem jmp_ind_meas {m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} (S : HybridSetup P m N Γ r₀) (t : ℝ≥0) (j : Fin N) :
    Measurable (fun ω => if S.r t ω = j then (1 : ℝ) else 0) := by
  have h : Measurable (S.r t) := (S.markov.adapted t).mono (S.𝓕.le t) le_rfl
  exact Measurable.ite (h (measurableSet_singleton j)) measurable_const measurable_const
theorem markov_mul (S : HybridSetup P m N Γ r₀) {s : ℝ≥0} (t : ℝ≥0) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[S.𝓕 s] Y) (hYb : ∃ C, ∀ ω, |Y ω| ≤ C) (j : Fin N) :
    ∫ ω, Y ω * (if S.r (s + t) ω = j then (1 : ℝ) else 0) ∂P =
      ∫ ω, Y ω * NormedSpace.exp ((t : ℝ) • Γ) (S.r s ω) j ∂P := by
  obtain ⟨C, hC⟩ := hYb
  have hYm : StronglyMeasurable Y := hY.mono (S.𝓕.le s)
  have hYi : Integrable Y P :=
    Integrable.of_bound hYm.aestronglyMeasurable C (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  set g : Ω → ℝ := fun ω => if S.r (s + t) ω = j then (1 : ℝ) else 0 with hg
  have hgm : Measurable g := jmp_ind_meas S (s + t) j
  have hgb : ∀ ω, |g ω| ≤ 1 := fun ω => by
    simp only [hg]; split_ifs <;> simp
  have hgi : Integrable g P :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hgb ω)
  have hYg : Integrable (Y * g) P := by
    refine Integrable.of_bound (hYm.aestronglyMeasurable.mul hgm.aestronglyMeasurable) C
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    calc |Y ω| * |g ω| ≤ C * 1 := by
          apply mul_le_mul (hC ω) (hgb ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
      _ = C := mul_one C
  have h1 : ∫ ω, Y ω * g ω ∂P = ∫ ω, (P[Y * g | S.𝓕 s]) ω ∂P :=
    (integral_condExp (S.𝓕.le s)).symm
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hY hYg hgi, S.markov.markov s t j]
    with ω h2 h3
  rw [h2, Pi.mul_apply]
  simp only [hg] at h3 ⊢
  rw [h3]
theorem jmp_grid_two (T : ℝ≥0) (n k : ℕ) : grid T (n + 1) (2 * k) = grid T n k := by
  unfold grid
  apply NNReal.eq
  push_cast
  field_simp
  ring
theorem jmp_grid_two' (T : ℝ≥0) (n k : ℕ) : grid T (n + 1) (2 * k + 2) = grid T n (k + 1) := by
  have := jmp_grid_two T n (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at this
  exact this
theorem jmp_chg_succ {N : ℕ} (r : ℝ≥0 → Ω → Fin N) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    chg r T n ω ≤ chg r T (n + 1) ω := by
  classical
  unfold chg
  let ψf : ℕ → ℕ := fun k =>
    if r (grid T (n + 1) (2 * k + 1)) ω ≠ r (grid T (n + 1) (2 * k)) ω then 2 * k else 2 * k + 1
  apply Finset.card_le_card_of_injOn ψf
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk ⊢
    obtain ⟨hk1, hk2⟩ := hk
    rw [pow_succ]
    by_cases h : r (grid T (n + 1) (2 * k + 1)) ω ≠ r (grid T (n + 1) (2 * k)) ω
    · simp only [ψf, if_pos h]
      exact ⟨by omega, h⟩
    · simp only [ψf, if_neg h]
      refine ⟨by omega, ?_⟩
      push Not at h
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, jmp_grid_two', h, jmp_grid_two]
      exact hk2
  · intro a _ b _ hab
    simp only [ψf] at hab
    split_ifs at hab <;> omega
theorem chg_mono (S : HybridSetup P m N Γ r₀) (T : ℝ≥0) (ω : Ω) :
    Monotone (fun n => chg S.r T n ω) :=
  monotone_nat_of_le_succ fun n => jmp_chg_succ S.r T n ω
theorem jmp_fun_meas {m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} (S : HybridSetup P m N Γ r₀) (t : ℝ≥0) (h : Fin N → ℝ) :
    Measurable (fun ω => h (S.r t ω)) := by
  have hr : Measurable (S.r t) := (S.markov.adapted t).mono (S.𝓕.le t) le_rfl
  exact (measurable_of_finite h).comp hr
theorem jmp_fun_int {m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] (S : HybridSetup P m N Γ r₀) (t : ℝ≥0)
    (h : Fin N → ℝ) : Integrable (fun ω => h (S.r t ω)) P := by
  refine Integrable.of_bound (jmp_fun_meas S t h).aestronglyMeasurable (∑ j, |h j|)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |h j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
theorem jmp_prob_change {m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : IsGenerator Γ) {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] (S : HybridSetup P m N Γ r₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t Δ : ℝ≥0, (Δ : ℝ) ≤ 1 →
      P.real {ω | S.r (t + Δ) ω ≠ S.r t ω} ≤ Δ * B := by
  obtain ⟨C, hC0, hC⟩ := expm_approx hΓ
  refine ⟨C + ∑ i, |Γ i i|, by positivity, fun t Δ hΔ => ?_⟩
  set B := C + ∑ i, |Γ i i| with hB
  set e : Matrix (Fin N) (Fin N) ℝ := NormedSpace.exp ((Δ : ℝ) • Γ) with he
  have hdiag : ∀ i, 1 - Δ * B ≤ e i i := by
    intro i
    have h1 := hC Δ Δ.2 hΔ i i
    simp only [if_true] at h1
    have h2 : |Γ i i| ≤ ∑ j, |Γ j j| :=
      Finset.single_le_sum (f := fun j => |Γ j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : (Δ : ℝ) ^ 2 ≤ Δ := by nlinarith [Δ.2]
    have h4 := (abs_le.mp h1).1
    have h5 : -(Δ * |Γ i i|) ≤ Δ * Γ i i := by
      have := neg_abs_le (Γ i i); nlinarith [Δ.2]
    nlinarith [Δ.2, mul_le_mul_of_nonneg_left h2 Δ.2, mul_le_mul_of_nonneg_left h3 hC0]
  set A := {ω | S.r (t + Δ) ω ≠ S.r t ω} with hA
  have hrm : ∀ s, Measurable (S.r s) := fun s => (S.markov.adapted s).mono (S.𝓕.le s) le_rfl
  have hAm : MeasurableSet A := by
    have : A = ⋃ i : Fin N, {ω | S.r t ω = i} ∩ {ω | S.r (t + Δ) ω ≠ i} := by
      ext ω; simp [hA]
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (hrm t (measurableSet_singleton i)).inter (hrm (t + Δ) (measurableSet_singleton i)).compl
  let Y : Fin N → Ω → ℝ := fun i ω => if S.r t ω = i then 1 else 0
  let I : Fin N → Ω → ℝ := fun i ω => if S.r (t + Δ) ω = i then 1 else 0
  have key : ∀ ω, A.indicator (fun _ => (1 : ℝ)) ω = 1 - ∑ i, Y i ω * I i ω := by
    intro ω
    rw [Finset.sum_eq_single (S.r t ω)]
    · simp only [Y, I, if_true, one_mul, Set.indicator, hA, Set.mem_setOf_eq]
      split_ifs <;> simp_all
    · intro b _ hb; simp [Y, Ne.symm hb]
    · simp
  have key2 : ∀ ω, ∑ i, Y i ω * e (S.r t ω) i = e (S.r t ω) (S.r t ω) := by
    intro ω
    rw [Finset.sum_eq_single (S.r t ω)]
    · simp [Y]
    · intro b _ hb; simp [Y, Ne.symm hb]
    · simp
  have hYm : ∀ i, StronglyMeasurable[S.𝓕 t] (Y i) := by
    intro i
    have : Measurable[S.𝓕 t] (Y i) :=
      Measurable.ite (S.markov.adapted t (measurableSet_singleton i)) measurable_const
        measurable_const
    exact this.stronglyMeasurable
  have hYb : ∀ i, ∃ C, ∀ ω, |Y i ω| ≤ C := fun i => ⟨1, fun ω => by
    simp only [Y]; split_ifs <;> simp⟩
  have hmm : ∀ i, ∫ ω, Y i ω * I i ω ∂P = ∫ ω, Y i ω * e (S.r t ω) i ∂P := fun i =>
    markov_mul S Δ (hYm i) (hYb i) i
  have hint : ∀ i, Integrable (fun ω => Y i ω * I i ω) P := by
    intro i
    have h1 : Measurable (fun ω => Y i ω * I i ω) :=
      ((hYm i).mono (S.𝓕.le t)).measurable.mul (jmp_ind_meas S (t + Δ) i)
    refine Integrable.of_bound h1.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    simp only [Y, I]; split_ifs <;> simp
  have hint2 : ∀ i, Integrable (fun ω => Y i ω * e (S.r t ω) i) P := by
    intro i
    have := jmp_fun_int S t (fun j => (if j = i then 1 else 0) * e j i)
    simpa [Y] using this
  have hreal : P.real A = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P := by
    exact (integral_indicator_one hAm).symm
  rw [hreal, integral_congr_ae (Eventually.of_forall key), integral_sub (integrable_const _)
    (integrable_finset_sum _ fun i _ => hint i), integral_finset_sum _ fun i _ => hint i]
  simp_rw [hmm]
  rw [← integral_finset_sum _ fun i _ => hint2 i]
  simp_rw [key2]
  have hge : ∫ ω, (1 - Δ * B) ∂P ≤ ∫ ω, e (S.r t ω) (S.r t ω) ∂P :=
    integral_mono (integrable_const _) (jmp_fun_int S t (fun j => e j j)) fun ω => hdiag _
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hge ⊢
  linarith
theorem jmp_grid_succ (T : ℝ≥0) (n k : ℕ) : grid T n (k + 1) = grid T n k + T / 2 ^ n := by
  unfold grid
  push_cast
  rw [add_mul, add_div, one_mul]
theorem jmp_chg_lint_eq {m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} (S : HybridSetup P m N Γ r₀) (T : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, (chg S.r T n ω : ℝ≥0∞) ∂P =
      ∑ k ∈ Finset.range (2 ^ n), P {ω | S.r (grid T n (k + 1)) ω ≠ S.r (grid T n k) ω} := by
  classical
  have hrm : ∀ s, Measurable (S.r s) := fun s => (S.markov.adapted s).mono (S.𝓕.le s) le_rfl
  have hAm : ∀ k, MeasurableSet {ω | S.r (grid T n (k + 1)) ω ≠ S.r (grid T n k) ω} := by
    intro k
    exact (measurableSet_eq_fun (hrm _) (hrm _)).compl
  have hpt : ∀ ω, (chg S.r T n ω : ℝ≥0∞) = ∑ k ∈ Finset.range (2 ^ n),
      {ω | S.r (grid T n (k + 1)) ω ≠ S.r (grid T n k) ω}.indicator 1 ω := by
    intro ω
    unfold chg
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun k _ => (measurable_one.indicator (hAm k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact lintegral_indicator_one (hAm k)
theorem chg_lint_le (hΓ : IsGenerator Γ) (S : HybridSetup P m N Γ r₀) (T : ℝ≥0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, ∫⁻ ω, (chg S.r T n ω : ℝ≥0∞) ∂P ≤ C := by
  obtain ⟨B, hB0, hB⟩ := jmp_prob_change hΓ S
  refine ⟨ENNReal.ofReal (T * B) + ENNReal.ofReal T, ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, fun n => ?_⟩
  rw [jmp_chg_lint_eq]
  by_cases hΔ : ((T / 2 ^ n : ℝ≥0) : ℝ) ≤ 1
  · calc ∑ k ∈ Finset.range (2 ^ n), P {ω | S.r (grid T n (k + 1)) ω ≠ S.r (grid T n k) ω}
        ≤ ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (((T / 2 ^ n : ℝ≥0) : ℝ) * B) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [jmp_grid_succ, ← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hB _ _ hΔ)
      _ = ENNReal.ofReal (T * B) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          field_simp
      _ ≤ _ := le_self_add
  · push Not at hΔ
    calc ∑ k ∈ Finset.range (2 ^ n), P {ω | S.r (grid T n (k + 1)) ω ≠ S.r (grid T n k) ω}
        ≤ ∑ k ∈ Finset.range (2 ^ n), (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun k _ => prob_le_one
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) := by simp
      _ ≤ ENNReal.ofReal T := by
          apply ENNReal.ofReal_le_ofReal
          push_cast at hΔ
          have : (0 : ℝ) < 2 ^ n := by positivity
          rw [lt_div_iff₀ this, one_mul] at hΔ
          linarith
      _ ≤ _ := le_add_self
theorem jmp_chg_meas {m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} (S : HybridSetup P m N Γ r₀) (T : ℝ≥0) (n : ℕ) :
    Measurable (fun ω => (chg S.r T n ω : ℝ≥0∞)) := by
  have hrm : ∀ s, Measurable (S.r s) := fun s => (S.markov.adapted s).mono (S.𝓕.le s) le_rfl
  have h : Measurable (fun ω => chg S.r T n ω) := by
    apply measurable_to_countable'
    intro K
    have : (fun ω => chg S.r T n ω) ⁻¹' {K} = ⋃ s ∈ (Finset.range (2 ^ n)).powerset.filter
        (fun s => s.card = K), ⋂ k ∈ Finset.range (2 ^ n),
          {ω | (S.r (grid T n (k + 1)) ω ≠ S.r (grid T n k) ω) ↔ k ∈ s} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter,
        Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_powerset, exists_prop]
      constructor
      · intro hK
        refine ⟨(Finset.range (2 ^ n)).filter
          (fun k => S.r (grid T n (k + 1)) ω ≠ S.r (grid T n k) ω), ⟨Finset.filter_subset _ _, hK⟩, ?_⟩
        intro k hk
        simp [hk]
      · rintro ⟨s, ⟨hs, hc⟩, h⟩
        rw [← hc]
        unfold chg
        congr 1
        ext k
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hk, hne⟩; exact (h k hk).1 hne
        · intro hk; exact ⟨hs hk, (h k (hs hk)).2 hk⟩
    rw [this]
    refine MeasurableSet.biUnion (Set.to_countable _) fun s _ => ?_
    refine MeasurableSet.biInter (Set.to_countable _) fun k _ => ?_
    have h1 : MeasurableSet {ω | S.r (grid T n (k + 1)) ω ≠ S.r (grid T n k) ω} :=
      (measurableSet_eq_fun (hrm _) (hrm _)).compl
    by_cases hks : k ∈ s
    · convert h1 using 1; ext ω; simp [hks]
    · convert h1.compl using 1; ext ω; simp [hks]
  exact measurable_from_nat.comp h
theorem chg_ae_bdd (hΓ : IsGenerator Γ) (S : HybridSetup P m N Γ r₀) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ n, chg S.r T n ω ≤ K := by
  obtain ⟨C, hC, hle⟩ := chg_lint_le hΓ S T
  have hmono : Monotone (fun n ω => (chg S.r T n ω : ℝ≥0∞)) := by
    intro a b hab ω
    exact Nat.cast_le.mpr (chg_mono S T ω hab)
  have hsup : ∫⁻ ω, ⨆ n, (chg S.r T n ω : ℝ≥0∞) ∂P < ⊤ := by
    rw [lintegral_iSup (jmp_chg_meas S T) hmono]
    exact lt_of_le_of_lt (iSup_le hle) hC
  have hfin := ae_lt_top' (Measurable.aemeasurable (Measurable.iSup (jmp_chg_meas S T)))
    hsup.ne
  filter_upwards [hfin] with ω hω
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hω.ne
  refine ⟨K, fun n => ?_⟩
  have : (chg S.r T n ω : ℝ≥0∞) < K := lt_of_le_of_lt (le_iSup (fun n => (chg S.r T n ω : ℝ≥0∞)) n) hK
  exact_mod_cast this.le
theorem jmp_pair {N : ℕ} {ρ : ℕ → Fin N} {a b : ℕ} (hab : a ≤ b) (h : ρ a ≠ ρ b) :
    ∃ i, a ≤ i ∧ i < b ∧ ρ (i + 1) ≠ ρ i := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd rfl h
  | succ b hab ih =>
    by_cases hb : ρ (b + 1) = ρ b
    · obtain ⟨i, h1, h2, h3⟩ := ih (by rw [← hb]; exact h)
      exact ⟨i, h1, by omega, h3⟩
    · exact ⟨b, hab, by omega, hb⟩
theorem jmp_grid_coe (T : ℝ≥0) (n k : ℕ) : (grid T n k : ℝ) = k * T / 2 ^ n := by
  unfold grid; push_cast; ring
theorem jmp_grid_scale (T : ℝ≥0) {n M : ℕ} (h : n ≤ M) (k : ℕ) :
    grid T M (k * 2 ^ (M - n)) = grid T n k := by
  apply NNReal.eq
  rw [jmp_grid_coe, jmp_grid_coe]
  have : (2 : ℝ) ^ M = 2 ^ (M - n) * 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [this]
  push_cast
  field_simp
theorem jmp_grid_le_iff {T : ℝ≥0} (hT : 0 < T) (M i j : ℕ) :
    grid T M i ≤ grid T M j ↔ i ≤ j := by
  rw [← NNReal.coe_le_coe, jmp_grid_coe, jmp_grid_coe]
  have hT' : (0 : ℝ) < T := hT
  rw [div_le_div_iff_of_pos_right (by positivity), mul_le_mul_iff_left₀ hT']
  exact_mod_cast Iff.rfl
theorem jmp_grid_lt_iff {T : ℝ≥0} (hT : 0 < T) (M i j : ℕ) :
    grid T M i < grid T M j ↔ i < j := by
  rw [lt_iff_not_ge, jmp_grid_le_iff hT, not_le]
theorem jmp_bad_change {N : ℕ} (ρ : ℝ≥0 → Fin N)
    (hrc : ∀ t, ∃ ε > 0, ∀ s, t ≤ s → s < t + ε → ρ s = ρ t)
    {T : ℝ≥0} (hT : 0 < T) (n k : ℕ) (v : ℝ≥0) (hv1 : grid T n k ≤ v)
    (hv2 : v < grid T n (k + 1)) (hne : ρ v ≠ ρ (grid T n k)) :
    ∃ M₀, n ≤ M₀ ∧ ∀ M ≥ M₀, ∃ i, k * 2 ^ (M - n) ≤ i ∧ i < (k + 1) * 2 ^ (M - n) ∧
      ρ (grid T M (i + 1)) ≠ ρ (grid T M i) := by
  obtain ⟨ε, hε, hεc⟩ := hrc v
  set δ : ℝ≥0 := min ε (grid T n (k + 1) - v) with hδ
  have hδ0 : 0 < δ := lt_min hε (tsub_pos_of_lt hv2)
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (T / δ : ℝ≥0) one_lt_two
  refine ⟨max M₀ n, le_max_right _ _, fun M hM => ?_⟩
  have hnM : n ≤ M := (le_max_right _ _).trans hM
  have h2M : (T / δ : ℝ≥0) < 2 ^ M :=
    hM₀.trans_le (pow_le_pow_right₀ (by norm_num) ((le_max_left _ _).trans hM))
  have hstep : T / 2 ^ M < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ0] at h2M
    rwa [mul_comm]
  set j := ⌈v * 2 ^ M / T⌉₊ with hj
  have hgj1 : v ≤ grid T M j := by
    unfold grid
    rw [le_div_iff₀ (by positivity)]
    have := Nat.le_ceil (v * 2 ^ M / T)
    rw [div_le_iff₀ hT] at this
    exact this
  have hgj2 : grid T M j < v + δ := by
    have h1 : (j : ℝ≥0) < v * 2 ^ M / T + 1 := Nat.ceil_lt_add_one (by positivity)
    have : grid T M j < v + T / 2 ^ M := by
      unfold grid
      rw [div_lt_iff₀ (by positivity)]
      calc (j : ℝ≥0) * T < (v * 2 ^ M / T + 1) * T := by gcongr
        _ = (v + T / 2 ^ M) * 2 ^ M := by
          field_simp
    exact this.trans_le (by gcongr)
  have hρj : ρ (grid T M j) = ρ v :=
    hεc _ hgj1 (hgj2.trans_le (by gcongr; exact min_le_left _ _))
  have hjlt : grid T M j < grid T n (k + 1) := by
    calc grid T M j < v + δ := hgj2
      _ ≤ v + (grid T n (k + 1) - v) := by gcongr; exact min_le_right _ _
      _ = grid T n (k + 1) := add_tsub_cancel_of_le hv2.le
  rw [← jmp_grid_scale T hnM] at hjlt hv1 hne
  have ha : k * 2 ^ (M - n) ≤ j := (jmp_grid_le_iff hT M _ _).1 (hv1.trans hgj1)
  have hb : j < (k + 1) * 2 ^ (M - n) := (jmp_grid_lt_iff hT M _ _).1 hjlt
  obtain ⟨i, hi1, hi2, hi3⟩ := jmp_pair (ρ := fun i => ρ (grid T M i)) ha
    (by show ρ (grid T M (k * 2 ^ (M - n))) ≠ ρ (grid T M j); rw [hρj]; exact Ne.symm hne)
  exact ⟨i, hi1, hi2.trans hb, hi3⟩
theorem gridL_mismatch (S : HybridSetup P m N Γ r₀) (T : ℝ≥0) (hT : 0 < T) (ω : Ω) (K : ℕ)
    (hK : ∀ n, chg S.r T n ω ≤ K) (n : ℕ) :
    volume {v : ℝ | v ∈ Set.Ico (0 : ℝ) T ∧
        S.r (gridL T n v.toNNReal) ω ≠ S.r v.toNNReal ω} ≤
      ENNReal.ofReal (K * T / 2 ^ n) := by
  classical
  set ρ : ℝ≥0 → Fin N := fun t => S.r t ω with hρ
  have hrc : ∀ t, ∃ ε > 0, ∀ s, t ≤ s → s < t + ε → ρ s = ρ t := S.markov.right_cont ω
  set Bad := (Finset.range (2 ^ n)).filter (fun k => ∃ v : ℝ≥0, grid T n k ≤ v ∧
    v < grid T n (k + 1) ∧ ρ v ≠ ρ (grid T n k)) with hBad
  have hcard : Bad.card ≤ K := by
    have hex : ∀ k ∈ Bad, ∃ M₀, n ≤ M₀ ∧ ∀ M ≥ M₀, ∃ i, k * 2 ^ (M - n) ≤ i ∧
        i < (k + 1) * 2 ^ (M - n) ∧ ρ (grid T M (i + 1)) ≠ ρ (grid T M i) := by
      intro k hk
      simp only [hBad, Finset.mem_filter] at hk
      obtain ⟨-, v, h1, h2, h3⟩ := hk
      exact jmp_bad_change ρ hrc hT n k v h1 h2 h3
    choose! M₀ hM₀n hM₀ using hex
    set M := Bad.sup M₀ with hM
    have hsurj : Set.SurjOn (fun i => i / 2 ^ (M - n))
        ((Finset.range (2 ^ M)).filter
          (fun i => S.r (grid T M (i + 1)) ω ≠ S.r (grid T M i) ω) : Finset ℕ)
        (Bad : Set ℕ) := by
      intro k hk
      have hk' : k ∈ Bad := hk
      have hMk : M₀ k ≤ M := Finset.le_sup (f := M₀) hk'
      have hnM : n ≤ M := (hM₀n k hk').trans hMk
      obtain ⟨i, hi1, hi2, hi3⟩ := hM₀ k hk' M hMk
      have hkn : k < 2 ^ n := by
        simp only [hBad, Finset.mem_filter, Finset.mem_range] at hk'; exact hk'.1
      have hpos : 0 < 2 ^ (M - n) := by positivity
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
        refine ⟨?_, hi3⟩
        calc i < (k + 1) * 2 ^ (M - n) := hi2
          _ ≤ 2 ^ n * 2 ^ (M - n) := Nat.mul_le_mul_right _ hkn
          _ = 2 ^ M := by rw [← pow_add, Nat.add_sub_cancel' hnM]
      · simp only
        exact Nat.div_eq_of_lt_le (by linarith) (by linarith)
    have := Finset.card_le_card_of_surjOn _ hsurj
    exact this.trans (hK M)
  have hcover : {v : ℝ | v ∈ Set.Ico (0 : ℝ) T ∧
      S.r (gridL T n v.toNNReal) ω ≠ S.r v.toNNReal ω} ⊆
      ⋃ k ∈ Bad, Set.Ico ((grid T n k : ℝ)) (grid T n (k + 1)) := by
    rintro v ⟨⟨hv0, hvT⟩, hne⟩
    set k := ⌊(v.toNNReal : ℝ) * 2 ^ n / T⌋₊ with hk
    have hvv : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv0
    have hT' : (0 : ℝ) < T := hT
    have hfl := Nat.floor_le (a := (v.toNNReal : ℝ) * 2 ^ n / T) (by positivity)
    have hfl2 := Nat.lt_floor_add_one ((v.toNNReal : ℝ) * 2 ^ n / T)
    rw [← hk, hvv] at hfl hfl2
    have hlo : (grid T n k : ℝ) ≤ v := by
      rw [jmp_grid_coe, div_le_iff₀ (by positivity)]
      rw [le_div_iff₀ hT'] at hfl
      linarith
    have hhi : v < (grid T n (k + 1) : ℝ) := by
      rw [jmp_grid_coe, lt_div_iff₀ (by positivity)]
      rw [div_lt_iff₀ hT'] at hfl2
      push_cast
      linarith
    have hkn : k < 2 ^ n := by
      have : (v * 2 ^ n / T : ℝ) < 2 ^ n := by
        rw [div_lt_iff₀ hT']
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
      have h2 : (k : ℝ) < 2 ^ n := lt_of_le_of_lt hfl this
      exact_mod_cast h2
    simp only [Set.mem_iUnion, Set.mem_Ico]
    refine ⟨k, ?_, hlo, hhi⟩
    simp only [hBad, Finset.mem_filter, Finset.mem_range]
    refine ⟨hkn, v.toNNReal, ?_, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, hvv]; exact hlo
    · rw [← NNReal.coe_lt_coe, hvv]; exact hhi
    · intro h
      apply hne
      have : gridL T n v.toNNReal = grid T n k := rfl
      rw [this]
      exact h.symm
  calc volume _ ≤ volume (⋃ k ∈ Bad, Set.Ico ((grid T n k : ℝ)) (grid T n (k + 1))) :=
        measure_mono hcover
    _ ≤ ∑ k ∈ Bad, volume (Set.Ico ((grid T n k : ℝ)) (grid T n (k + 1))) :=
        measure_biUnion_finset_le _ _
    _ = ∑ k ∈ Bad, ENNReal.ofReal (T / 2 ^ n) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.volume_Ico, jmp_grid_coe, jmp_grid_coe]
        congr 1
        push_cast
        ring
    _ = Bad.card * ENNReal.ofReal (T / 2 ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * ENNReal.ofReal (T / 2 ^ n) := by
        gcongr
    _ = ENNReal.ofReal (K * T / 2 ^ n) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_div_assoc]
end Jumps
end You2015.Asymp.Lib


