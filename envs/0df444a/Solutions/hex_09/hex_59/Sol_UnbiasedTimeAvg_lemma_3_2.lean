-- Prove2me | solution 1 for UnbiasedTimeAvg.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T18:09:17.130677+00:00
-- url     : https://prove2.me/submissions/8ed1a196-f413-4200-88c8-99e3e8264399

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel
import Definitions.hex_54.hex_07.Def_UnbiasedTimeAvg_AssumptionA1
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Definitions.hex_7e.hex_54.Def_UnbiasedTimeAvg_levelEstimator
import Definitions.hex_e0.hex_b8.Def_UnbiasedTimeAvg_singleTermEstimator
import Definitions.hex_e1.hex_2d.Def_UnbiasedTimeAvg_costZ
import Theorems.hex_83.hex_15.Thm_UnbiasedTimeAvg_proposition_B_1
import Theorems.hex_a0.hex_56.Thm_UnbiasedTimeAvg_theorem_3_1
import Theorems.hex_86.hex_7f.Thm_UnbiasedTimeAvg_lemma_F_1
import Theorems.hex_c4.hex_6d.Thm_UnbiasedTimeAvg_lemma_F_2

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private lemma memLp_f_coupledChain_aux
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) (i m : ℕ) :
    MemLp (fun ω => f (coupledChain g x₀ U i m ω)) 2 P := by
  have hB := (proposition_B_1 hM (i : ℤ) (m : ℤ) (m : ℤ) (by omega) (by omega)).1
  have hId : IdentDistrib (fun ω => f (coupledChain g x₀ U (i : ℤ) (m : ℤ) ω))
      (fun ω => f (coupledChain g x₀ U ((i : ℤ) + (m : ℤ)) 0 ω)) P P :=
    hB.comp (hM.measurable_f.comp measurable_fst)
  have hcast : ((i : ℤ) + (m : ℤ)) = ((i + m : ℕ) : ℤ) := by push_cast; ring
  rw [hcast] at hId
  exact (hId.memLp_iff (p := 2)).mpr (hM.memLp_f (i + m))

private lemma integral_f_coupledChain_eq
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) (i m : ℕ) :
    ∫ ω, f (coupledChain g x₀ U i m ω) ∂P =
      ∫ ω, f (coupledChain g x₀ U ((i + m : ℕ) : ℤ) 0 ω) ∂P := by
  have hB := (proposition_B_1 hM (i : ℤ) (m : ℤ) (m : ℤ) (by omega) (by omega)).1
  have hId : IdentDistrib (fun ω => f (coupledChain g x₀ U (i : ℤ) (m : ℤ) ω))
      (fun ω => f (coupledChain g x₀ U ((i : ℤ) + (m : ℤ)) 0 ω)) P P :=
    hB.comp (hM.measurable_f.comp measurable_fst)
  have hcast : ((i : ℤ) + (m : ℤ)) = ((i + m : ℕ) : ℤ) := by push_cast; ring
  rw [hcast] at hId
  exact hId.integral_eq

private lemma memLp_levelEstimator_aux
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) (b' k l : ℕ) :
    MemLp (levelEstimator g x₀ U f b' k l) 2 P := by
  unfold levelEstimator
  exact (memLp_finsetSum (Finset.Ico b' k) (fun i _ =>
    memLp_f_coupledChain_aux hM i (k * (2 ^ l - 1)))).const_mul _

private lemma drivenChain_factor
    {Ω F F' : Type*} (g : F → F' → F) (x₀ : F) (U : ℤ → Ω → F') (s : ℤ) (n : ℕ) (ω : Ω) :
    drivenChain g x₀ U s n ω =
      drivenChain g x₀ (fun i (u : ℤ → F') => u i) s n (fun i => U i ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [drivenChain]
    rw [ih]

private lemma measurable_drivenChain_det
    {F F' : Type*} [MeasurableSpace F] [MeasurableSpace F']
    (g : F → F' → F) (hg : Measurable (Function.uncurry g)) (x₀ : F) (s : ℤ) (n : ℕ) :
    Measurable (drivenChain g x₀ (fun i (u : ℤ → F') => u i) s n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun u : ℤ → F' =>
      Function.uncurry g (drivenChain g x₀ (fun i (u : ℤ → F') => u i) s n u, u (s + n)))
    exact hg.comp (ih.prodMk (measurable_pi_apply (s + n)))

private lemma measurable_levelEstimator_det
    {F F' : Type*} [MeasurableSpace F] [MeasurableSpace F']
    (g : F → F' → F) (hg : Measurable (Function.uncurry g)) (x₀ : F)
    (f : F → ℝ) (hf : Measurable f) (b' k l : ℕ) :
    Measurable (levelEstimator g x₀ (fun i (u : ℤ → F') => u i) f b' k l) := by
  unfold levelEstimator coupledChain
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  exact hf.comp (measurable_drivenChain_det g hg x₀ _ _)

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) {ν : ℕ → ℝ} (hA1 : AssumptionA1 P U g f x₀ ν)
    (b' k : ℕ) (hk : 1 ≤ k) (hb' : 2 * b' ≤ k)
    (p : ℕ → ℝ) (hp_pos : ∀ l, 0 < p l)
    (N : Ω → ℕ) (hN : Measurable N) (hN_indep : IndepFun N (fun ω i => U i ω) P)
    (hN_law : ∀ l, P {ω | N ω = l} = ENNReal.ofReal (p l))
    (μ : ℝ) (hμ : Tendsto (fun h : ℕ => ∫ ω, f (coupledChain g x₀ U h 0 ω) ∂P) atTop (𝓝 μ)) :
    let M : ℝ≥0∞ := ENNReal.ofReal (2 * (nuBar ν (b' / 2)) ^ 2 * (1 / p 0 + 1 / p 1)) +
      ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℤ) - j) *
        (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) ^ 2 / p (j + 2))
    costZ p k ≤ 3 * k * ∑' l : ℕ, 2 ^ l * p l ∧
    (k : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal ((singleTermEstimator g x₀ U f b' k p N ω) ^ 2) ∂P ≤ M ∧
    (M ≠ ⊤ → MemLp (singleTermEstimator g x₀ U f b' k p N) 2 P ∧
      ∫ ω, (levelEstimator g x₀ U f b' k 0 ω + singleTermEstimator g x₀ U f b' k p N ω) ∂P = μ) := by
  intro M
  -- Part 1: cost bound (exact identity)
  have hcost : costZ p k ≤ 3 * (k : ℝ) * ∑' l : ℕ, (2 : ℝ) ^ l * p l := by
    unfold costZ
    have heq : (fun l : ℕ => p l * (3 * (k : ℝ) * (2 : ℝ) ^ l)) =
        fun l : ℕ => (3 * (k : ℝ)) * ((2 : ℝ) ^ l * p l) := by
      ext l; ring
    rw [heq, tsum_mul_left]
  -- Setup Y for Theorem 3.1
  set Y : ℕ → Ω → ℝ := fun j ω =>
    levelEstimator g x₀ U f b' k (j + 1) ω - levelEstimator g x₀ U f b' k 0 ω with hY_def
  have hinc_eq : ∀ l ω, increment Y l ω =
      levelEstimator g x₀ U f b' k (l + 1) ω - levelEstimator g x₀ U f b' k l ω := by
    intro l ω
    cases l with
    | zero => rfl
    | succ l' => simp [increment, hY_def]
  have hZ_eq : singleTermEstimator g x₀ U f b' k p N =
      fun ω => increment Y (N ω) ω / p (N ω) := by
    ext ω
    unfold singleTermEstimator
    rw [hinc_eq]
  have hY_memLp : ∀ l, MemLp (Y l) 2 P := fun l =>
    (memLp_levelEstimator_aux hM b' k (l + 1)).sub (memLp_levelEstimator_aux hM b' k 0)
  have hN_indep_Y : IndepFun N (fun ω l => Y l ω) P := by
    let Φ : (ℤ → F') → (ℕ → ℝ) := fun u l =>
      levelEstimator g x₀ (fun i u => u i) f b' k (l + 1) u -
        levelEstimator g x₀ (fun i u => u i) f b' k 0 u
    have hΦ_meas : Measurable Φ := by
      apply measurable_pi_lambda
      intro l
      exact (measurable_levelEstimator_det g hM.measurable_g x₀ f hM.measurable_f b' k (l + 1)).sub
        (measurable_levelEstimator_det g hM.measurable_g x₀ f hM.measurable_f b' k 0)
    have hcomp := hN_indep.comp measurable_id hΦ_meas
    have hfun : Φ ∘ (fun ω i => U i ω) = fun ω l => Y l ω := by
      ext ω l
      simp only [Function.comp_apply, Φ, hY_def, levelEstimator, coupledChain]
      congr 1
      · congr 1; apply Finset.sum_congr rfl; intro i _
        rw [← drivenChain_factor]
      · congr 1; apply Finset.sum_congr rfl; intro i _
        rw [← drivenChain_factor]
    rwa [Function.id_comp, hfun] at hcomp
  have hμY : Tendsto (fun l : ℕ => ∫ ω, Y l ω ∂P) atTop
      (𝓝 (μ - ∫ ω, levelEstimator g x₀ U f b' k 0 ω ∂P)) := by
    have hkb'_pos : (0 : ℝ) < (k : ℝ) - (b' : ℝ) := by
      have : (2 : ℝ) * (b' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb'
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hfkl_lim : Tendsto (fun l : ℕ => ∫ ω, levelEstimator g x₀ U f b' k (l + 1) ω ∂P)
        atTop (𝓝 μ) := by
      have hrew : ∀ l : ℕ, ∫ ω, levelEstimator g x₀ U f b' k (l + 1) ω ∂P =
          (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k,
            ∫ ω, f (coupledChain g x₀ U ((i + k * (2 ^ (l + 1) - 1) : ℕ) : ℤ) 0 ω) ∂P := by
        intro l
        unfold levelEstimator
        rw [integral_const_mul, integral_finsetSum]
        · congr 1
          apply Finset.sum_congr rfl
          intro i _
          exact integral_f_coupledChain_eq hM i (k * (2 ^ (l + 1) - 1))
        · intro i _
          exact (memLp_f_coupledChain_aux hM i (k * (2 ^ (l + 1) - 1))).integrable one_le_two
      have hterm : ∀ i ∈ Finset.Ico b' k,
          Tendsto (fun l : ℕ =>
            ∫ ω, f (coupledChain g x₀ U ((i + k * (2 ^ (l + 1) - 1) : ℕ) : ℤ) 0 ω) ∂P)
            atTop (𝓝 μ) := by
        intro i _
        have hidx : Tendsto (fun l : ℕ => i + k * (2 ^ (l + 1) - 1)) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro B
          refine ⟨B, fun l hl => ?_⟩
          have h1 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
          have h2 : l ≤ 2 ^ (l + 1) - 1 := by omega
          have h3 : 2 ^ (l + 1) - 1 ≤ k * (2 ^ (l + 1) - 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        exact hμ.comp hidx
      have hsum_lim := tendsto_finsetSum (Finset.Ico b' k) hterm
      have hmul_lim := hsum_lim.const_mul (1 / ((k : ℝ) - (b' : ℝ)))
      have hval : (1 / ((k : ℝ) - (b' : ℝ))) * ∑ _i ∈ Finset.Ico b' k, μ = μ := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : b' ≤ k)]
        field_simp [hkb'_pos.ne']
      rw [hval] at hmul_lim
      exact hmul_lim.congr (fun l => (hrew l).symm)
    have hsub_lim := hfkl_lim.sub (tendsto_const_nhds (x := ∫ ω, levelEstimator g x₀ U f b' k 0 ω ∂P))
    refine hsub_lim.congr (fun l => ?_)
    symm
    exact integral_sub ((memLp_levelEstimator_aux hM b' k (l + 1)).integrable one_le_two)
      ((memLp_levelEstimator_aux hM b' k 0).integrable one_le_two)
  -- Per-term bounds from Lemma F.1 and Lemma F.2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hF1 := lemma_F_1 hA1.seq b' k hk hb'
  have hF2 : ∀ l : ℕ, ∫ ω, (increment Y l ω) ^ 2 ∂P ≤ nuKL ν b' k l := fun l =>
    lemma_F_2 hM hA1 b' k hk hb' l
  set a : ℕ → ℝ := fun l => (∫ ω, (increment Y l ω) ^ 2 ∂P) / p l with ha_def
  have ha_nonneg : ∀ l, 0 ≤ a l := fun l =>
    div_nonneg (integral_nonneg (fun ω => sq_nonneg _)) (hp_pos l).le
  set bterm : ℕ → ℝ := fun j =>
    (2 : ℝ) ^ ((1 : ℤ) - (j : ℤ)) *
      (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) ^ 2 / p (j + 2) with hbterm_def
  have hbterm_nonneg : ∀ j, 0 ≤ bterm j := fun j => by
    rw [hbterm_def]
    exact div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hp_pos _).le
  have hc01_bound : (k : ℝ) * a 0 + (k : ℝ) * a 1 ≤
      2 * (nuBar ν (b' / 2)) ^ 2 * (1 / p 0 + 1 / p 1) := by
    have h0 : (k : ℝ) * ∫ ω, (increment Y 0 ω) ^ 2 ∂P ≤ 2 * (nuBar ν (b' / 2)) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (hF2 0) hk_pos.le) (hF1.1 0)
    have h1 : (k : ℝ) * ∫ ω, (increment Y 1 ω) ^ 2 ∂P ≤ 2 * (nuBar ν (b' / 2)) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (hF2 1) hk_pos.le) (hF1.1 1)
    have hd0 : (k : ℝ) * a 0 ≤ 2 * (nuBar ν (b' / 2)) ^ 2 / p 0 := by
      rw [ha_def, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h0 (hp_pos 0).le
    have hd1 : (k : ℝ) * a 1 ≤ 2 * (nuBar ν (b' / 2)) ^ 2 / p 1 := by
      rw [ha_def, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 (hp_pos 1).le
    have : 2 * (nuBar ν (b' / 2)) ^ 2 * (1 / p 0 + 1 / p 1) =
        2 * (nuBar ν (b' / 2)) ^ 2 / p 0 + 2 * (nuBar ν (b' / 2)) ^ 2 / p 1 := by ring
    linarith
  have htail_bound : ∀ j : ℕ, (k : ℝ) * a (j + 2) ≤ bterm j := by
    intro j
    have hF1j := hF1.2 (j + 2) (by omega)
    have hexp : ((3 : ℤ) - ((j + 2 : ℕ) : ℤ)) = (1 : ℤ) - (j : ℤ) := by omega
    have hj2 : (j + 2) - 2 = j := by omega
    have hj1 : (j + 2) - 1 = j + 1 := by omega
    rw [hexp, hj2, hj1] at hF1j
    have hmul : (k : ℝ) * ∫ ω, (increment Y (j + 2) ω) ^ 2 ∂P ≤
        (2 : ℝ) ^ ((1 : ℤ) - (j : ℤ)) *
          (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (hF2 (j + 2)) hk_pos.le) hF1j
    rw [ha_def, hbterm_def, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul (hp_pos (j + 2)).le
  -- Helper when M ≠ ⊤
  have hfinite : M ≠ ⊤ →
      MemLp (singleTermEstimator g x₀ U f b' k p N) 2 P ∧
      ∫ ω, (levelEstimator g x₀ U f b' k 0 ω + singleTermEstimator g x₀ U f b' k p N ω) ∂P = μ ∧
      (k : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal ((singleTermEstimator g x₀ U f b' k p N ω) ^ 2) ∂P ≤ M := by
    intro hM_ne_top
    have htsum_ne_top : (∑' j : ℕ, ENNReal.ofReal (bterm j)) ≠ ⊤ := by
      intro htop
      apply hM_ne_top
      change ENNReal.ofReal _ + ∑' j : ℕ, ENNReal.ofReal (bterm j) = ⊤
      rw [htop, add_top]
    have hbterm_summable : Summable bterm := by
      have htoReal : Summable (fun j : ℕ => (ENNReal.ofReal (bterm j)).toReal) :=
        ENNReal.summable_toReal htsum_ne_top
      exact htoReal.congr (fun j => ENNReal.toReal_ofReal (hbterm_nonneg j))
    have hka_tail_summable : Summable (fun j : ℕ => (k : ℝ) * a (j + 2)) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg hk_pos.le (ha_nonneg _)) htail_bound hbterm_summable
    have hka_summable : Summable (fun l : ℕ => (k : ℝ) * a l) :=
      (summable_nat_add_iff 2).mp hka_tail_summable
    have ha_summable : Summable a := by
      have := hka_summable.mul_left (k : ℝ)⁻¹
      simpa [inv_mul_cancel_left₀ hk_pos.ne'] using this
    have h31 := theorem_3_1 Y hY_memLp (μ - ∫ ω, levelEstimator g x₀ U f b' k 0 ω ∂P)
      hμY p hp_pos N hN hN_indep_Y hN_law ha_summable
    rw [← hZ_eq] at h31
    obtain ⟨hZ_memLp, hZ_int, hZ_sq⟩ := h31
    have hunbiased : ∫ ω, (levelEstimator g x₀ U f b' k 0 ω +
        singleTermEstimator g x₀ U f b' k p N ω) ∂P = μ := by
      rw [integral_add ((memLp_levelEstimator_aux hM b' k 0).integrable one_le_two)
        (hZ_memLp.integrable one_le_two), hZ_int]
      ring
    have hlint : ∫⁻ ω, ENNReal.ofReal ((singleTermEstimator g x₀ U f b' k p N ω) ^ 2) ∂P =
        ENNReal.ofReal (∫ ω, (singleTermEstimator g x₀ U f b' k p N ω) ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hZ_memLp.integrable_sq
        (Filter.Eventually.of_forall (fun ω => sq_nonneg _))).symm
    have hbound_real : (k : ℝ) * ∑' l : ℕ, a l ≤
        2 * (nuBar ν (b' / 2)) ^ 2 * (1 / p 0 + 1 / p 1) + ∑' j : ℕ, bterm j := by
      rw [← tsum_mul_left]
      have hsplit := hka_summable.sum_add_tsum_nat_add 2
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
      have htsum_le : ∑' j : ℕ, (k : ℝ) * a (j + 2) ≤ ∑' j : ℕ, bterm j :=
        hka_tail_summable.tsum_le_tsum htail_bound hbterm_summable
      linarith
    have hbound_enn : (k : ℝ≥0∞) *
        ∫⁻ ω, ENNReal.ofReal ((singleTermEstimator g x₀ U f b' k p N ω) ^ 2) ∂P ≤ M := by
      have hZ_sq' : ∫ ω, (singleTermEstimator g x₀ U f b' k p N ω) ^ 2 ∂P = ∑' l : ℕ, a l := by
        simpa only [hZ_eq, ha_def] using hZ_sq
      rw [hlint, hZ_sq']
      have hk_enn : (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := by
        rw [ENNReal.ofReal_natCast]
      rw [hk_enn, ← ENNReal.ofReal_mul hk_pos.le]
      calc ENNReal.ofReal ((k : ℝ) * ∑' l : ℕ, a l)
          ≤ ENNReal.ofReal (2 * (nuBar ν (b' / 2)) ^ 2 * (1 / p 0 + 1 / p 1) +
              ∑' j : ℕ, bterm j) := ENNReal.ofReal_le_ofReal hbound_real
        _ = ENNReal.ofReal (2 * (nuBar ν (b' / 2)) ^ 2 * (1 / p 0 + 1 / p 1)) +
              ENNReal.ofReal (∑' j : ℕ, bterm j) :=
            ENNReal.ofReal_add
              (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
                (add_nonneg (div_nonneg zero_le_one (hp_pos 0).le)
                  (div_nonneg zero_le_one (hp_pos 1).le)))
              (tsum_nonneg hbterm_nonneg)
        _ = M := by
            congr 1
            exact ENNReal.ofReal_tsum_of_nonneg hbterm_nonneg hbterm_summable
    exact ⟨hZ_memLp, hunbiased, hbound_enn⟩
  refine ⟨hcost, ?_, ?_⟩
  · by_cases hM : M = ⊤
    · rw [hM]; exact le_top
    · exact (hfinite hM).2.2
  · intro hM
    exact ⟨(hfinite hM).1, (hfinite hM).2.1⟩
