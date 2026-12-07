-- Prove2me | solution 1 for UnbiasedTimeAvg.lemma_E_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T17:45:43.61373+00:00
-- url     : https://prove2.me/submissions/77f7f1ad-5f68-4ef8-ac30-41b1bb0aba2e

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel
import Definitions.hex_54.hex_07.Def_UnbiasedTimeAvg_AssumptionA1
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Definitions.hex_39.hex_73.Def_UnbiasedTimeAvg_timeAvgEstimator
import Definitions.hex_7e.hex_54.Def_UnbiasedTimeAvg_levelEstimator
import Theorems.hex_86.hex_0d.Thm_UnbiasedTimeAvg_lemma_2_1

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private lemma sqrt_variance_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Real.sqrt (variance (fun ω => X ω + Y ω) P) ≤
      Real.sqrt (variance X P) + Real.sqrt (variance Y P) := by
  set μX : ℝ := ∫ ω, X ω ∂P
  set μY : ℝ := ∫ ω, Y ω ∂P
  let Xc : Ω → ℝ := fun ω => X ω - μX
  let Yc : Ω → ℝ := fun ω => Y ω - μY
  have hXc : MemLp Xc 2 P := hX.sub (memLp_const μX)
  have hYc : MemLp Yc 2 P := hY.sub (memLp_const μY)
  have hvarX : variance X P = ∫ ω, (Xc ω) ^ 2 ∂P := by
    rw [variance_eq_integral hX.aemeasurable]
  have hvarY : variance Y P = ∫ ω, (Yc ω) ^ 2 ∂P := by
    rw [variance_eq_integral hY.aemeasurable]
  have hvarXY : variance (fun ω => X ω + Y ω) P = ∫ ω, (Xc ω + Yc ω) ^ 2 ∂P := by
    have hXY : MemLp (fun ω => X ω + Y ω) 2 P := hX.add hY
    rw [variance_eq_integral hXY.aemeasurable]
    have hmean : ∫ ω, (X ω + Y ω) ∂P = μX + μY :=
      integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)
    rw [hmean]
    congr 1
    funext ω
    simp only [Xc, Yc]
    ring
  have hint_sqX : Integrable (fun ω => (Xc ω) ^ 2) P := hXc.integrable_sq
  have hint_sqY : Integrable (fun ω => (Yc ω) ^ 2) P := hYc.integrable_sq
  have hint_mul : Integrable (fun ω => Xc ω * Yc ω) P := hXc.integrable_mul hYc
  have hexpand : ∫ ω, (Xc ω + Yc ω) ^ 2 ∂P =
      (∫ ω, (Xc ω) ^ 2 ∂P) + 2 * (∫ ω, Xc ω * Yc ω ∂P) + ∫ ω, (Yc ω) ^ 2 ∂P := by
    have hpt : (fun ω => (Xc ω + Yc ω) ^ 2) =
        fun ω => ((Xc ω) ^ 2 + 2 * (Xc ω * Yc ω)) + (Yc ω) ^ 2 := by
      funext ω; ring
    have hint1 : Integrable (fun ω => (Xc ω) ^ 2 + 2 * (Xc ω * Yc ω)) P :=
      hint_sqX.add (hint_mul.const_mul 2)
    rw [hpt, integral_add hint1 hint_sqY, integral_add hint_sqX (hint_mul.const_mul 2),
      integral_const_mul]
  have hcs : ∫ ω, Xc ω * Yc ω ∂P ≤
      Real.sqrt (∫ ω, (Xc ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Yc ω) ^ 2 ∂P) := by
    set a : ℝ := ∫ ω, (Xc ω) ^ 2 ∂P
    set b : ℝ := ∫ ω, Xc ω * Yc ω ∂P
    set c : ℝ := ∫ ω, (Yc ω) ^ 2 ∂P
    have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
    have hc : 0 ≤ c := integral_nonneg fun _ => sq_nonneg _
    have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c := fun t => by
      have h1 : 0 ≤ ∫ ω, (t * Xc ω - Yc ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
      have h2 : ∫ ω, (t * Xc ω - Yc ω) ^ 2 ∂P = a * t ^ 2 - 2 * b * t + c := by
        have hpt : (fun ω => (t * Xc ω - Yc ω) ^ 2) =
            fun ω => (t ^ 2 * (Xc ω) ^ 2 - (2 * t) * (Xc ω * Yc ω)) + (Yc ω) ^ 2 := by
          funext ω; ring
        have hint1 : Integrable (fun ω => t ^ 2 * (Xc ω) ^ 2 - (2 * t) * (Xc ω * Yc ω)) P :=
          (hint_sqX.const_mul _).sub (hint_mul.const_mul _)
        rw [hpt, integral_add hint1 hint_sqY,
          integral_sub (hint_sqX.const_mul _) (hint_mul.const_mul _),
          integral_const_mul, integral_const_mul]
        ring
      linarith
    have hb2 : b ^ 2 ≤ a * c := by
      by_cases ha0 : a = 0
      · by_contra hgt
        push Not at hgt
        have hb0 : b ≠ 0 := by
          intro h; rw [h, ha0] at hgt; norm_num at hgt
        have := hquad ((c + 1) / (2 * b))
        rw [ha0] at this
        have hcalc : 0 * ((c + 1) / (2 * b)) ^ 2 - 2 * b * ((c + 1) / (2 * b)) + c = -1 := by
          field_simp; ring
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have := hquad (b / a)
        have hcalc : a * (b / a) ^ 2 - 2 * b * (b / a) + c = (a * c - b ^ 2) / a := by
          field_simp; ring
        rw [hcalc, div_nonneg_iff] at this
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    have hle : b ≤ Real.sqrt (a * c) := by
      calc b ≤ |b| := le_abs_self b
        _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
        _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hb2
    rwa [Real.sqrt_mul ha] at hle
  rw [hvarXY, hvarX, hvarY, hexpand]
  have h1 : 0 ≤ Real.sqrt (∫ ω, (Xc ω) ^ 2 ∂P) + Real.sqrt (∫ ω, (Yc ω) ^ 2 ∂P) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨h1, ?_⟩
  have hsqX : Real.sqrt (∫ ω, (Xc ω) ^ 2 ∂P) ^ 2 = ∫ ω, (Xc ω) ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hsqY : Real.sqrt (∫ ω, (Yc ω) ^ 2 ∂P) ^ 2 = ∫ ω, (Yc ω) ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  nlinarith

private lemma sqrt_variance_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Real.sqrt (variance (fun ω => X ω - Y ω) P) ≤
      Real.sqrt (variance X P) + Real.sqrt (variance Y P) := by
  have h := sqrt_variance_add_le hX hY.neg
  have hneg : variance (-Y) P = variance Y P := by
    have : (-Y : Ω → ℝ) = fun ω => (-1 : ℝ) * Y ω := by funext ω; simp
    rw [this, variance_const_mul]
    norm_num
  have hsub_eq : (fun ω => X ω - Y ω) = fun ω => X ω + (-Y) ω := by funext ω; simp [sub_eq_add_neg]
  rw [hsub_eq, ← hneg]
  exact h

private lemma memLp_finset_sum_chain
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ} {x₀ : F}
    (hM : ChainModel P U g f x₀) (s : Finset ℕ) :
    MemLp (fun ω => ∑ i ∈ s, f (coupledChain g x₀ U i 0 ω)) 2 P := by
  have := memLp_finsetSum s fun i _ => hM.memLp_f i
  simpa [Finset.sum_apply] using this

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) {ν : ℕ → ℝ} (hA1 : AssumptionA1 P U g f x₀ ν)
    (b b' k : ℕ) (hk : 1 ≤ k) (hbb' : b ≤ b') (hb' : 2 * b' ≤ k) :
    Real.sqrt (variance (fun ω => levelEstimator g x₀ U f b' k 0 ω -
        timeAvgEstimator g x₀ U f b k ω) P)
      ≤ 25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b) := by
  have hnu_nonneg : 0 ≤ nuBar ν 0 := tsum_nonneg fun _ => Real.sqrt_nonneg _
  have hlevel0 : levelEstimator g x₀ U f b' k 0 = timeAvgEstimator g x₀ U f b' k := by
    funext ω
    simp [levelEstimator, timeAvgEstimator]
  rw [hlevel0]
  by_cases hbeq : b = b'
  · subst hbeq
    have hzero : (fun ω => timeAvgEstimator g x₀ U f b k ω - timeAvgEstimator g x₀ U f b k ω) =
        fun _ => (0 : ℝ) := by funext ω; ring
    rw [hzero, variance_eq_integral (aemeasurable_const)]
    simp
  have hblt : b < b' := lt_of_le_of_ne hbb' hbeq
  set m₁ : ℕ := k - b'
  set m₂ : ℕ := b' - b
  have hm₁_pos : 0 < m₁ := by omega
  have hm₂_pos : 0 < m₂ := by omega
  have hkb'_eq : b' + m₁ = k := by omega
  have hbb'_eq : b + m₂ = b' := by omega
  have hkb_pos : (0 : ℝ) < (k : ℝ) - b := by
    have : b < k := by omega
    have : (b : ℝ) < (k : ℝ) := Nat.cast_lt.mpr this
    linarith
  have hm₁_cast : (m₁ : ℝ) = (k : ℝ) - b' := Nat.cast_sub (by omega)
  have hm₂_cast : (m₂ : ℝ) = (b' : ℝ) - b := Nat.cast_sub hbb'
  let A : Ω → ℝ := fun ω => (1 / (m₁ : ℝ)) * ∑ i ∈ Finset.Ico b' (b' + m₁), f (coupledChain g x₀ U i 0 ω)
  let B : Ω → ℝ := fun ω => (1 / (m₂ : ℝ)) * ∑ i ∈ Finset.Ico b (b + m₂), f (coupledChain g x₀ U i 0 ω)
  set c : ℝ := (m₂ : ℝ) / ((k : ℝ) - b)
  have hc_nonneg : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (le_of_lt hkb_pos)
  have hdiff : (fun ω => timeAvgEstimator g x₀ U f b' k ω - timeAvgEstimator g x₀ U f b k ω) =
      fun ω => c * (A ω - B ω) := by
    funext ω
    simp only [timeAvgEstimator, A, B, c, hkb'_eq, hbb'_eq, hm₁_cast, hm₂_cast]
    have hsum_split : ∑ i ∈ Finset.Ico b k, f (coupledChain g x₀ U i 0 ω) =
        (∑ i ∈ Finset.Ico b b', f (coupledChain g x₀ U i 0 ω)) +
        ∑ i ∈ Finset.Ico b' k, f (coupledChain g x₀ U i 0 ω) :=
      (Finset.sum_Ico_consecutive _ hbb' (by omega)).symm
    rw [hsum_split]
    have h1 : (k : ℝ) - b' ≠ 0 := by
      have : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁_pos
      linarith
    have h2 : (k : ℝ) - b ≠ 0 := ne_of_gt hkb_pos
    have h3 : (b' : ℝ) - b ≠ 0 := by
      have : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂_pos
      linarith
    field_simp
    ring
  rw [hdiff, variance_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nonneg]
  have hA_memLp : MemLp A 2 P := (memLp_finset_sum_chain hM _).const_mul _
  have hB_memLp : MemLp B 2 P := (memLp_finset_sum_chain hM _).const_mul _
  have hsub := sqrt_variance_sub_le hA_memLp hB_memLp
  have hA_bound : Real.sqrt (variance A P) ≤ 5 * nuBar ν 0 / Real.sqrt m₁ :=
    lemma_2_1 hM hA1 b' m₁ hm₁_pos
  have hB_bound : Real.sqrt (variance B P) ≤ 5 * nuBar ν 0 / Real.sqrt m₂ :=
    lemma_2_1 hM hA1 b m₂ hm₂_pos
  have hstep1 : c * Real.sqrt (variance (fun ω => A ω - B ω) P) ≤
      c * (5 * nuBar ν 0 / Real.sqrt m₁ + 5 * nuBar ν 0 / Real.sqrt m₂) :=
    mul_le_mul_of_nonneg_left (hsub.trans (add_le_add hA_bound hB_bound)) hc_nonneg
  have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm₁_pos_r : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁_pos
  have hm₂_pos_r : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂_pos
  have hk_le_2kb : (k : ℝ) ≤ 2 * ((k : ℝ) - b) := by
    have : 2 * b ≤ k := by omega
    have : (2 : ℝ) * b ≤ k := by exact_mod_cast this
    linarith
  have hk_le_2m₁ : (k : ℝ) ≤ 2 * (m₁ : ℝ) := by
    have : k ≤ 2 * m₁ := by omega
    exact_mod_cast this
  have h2m₂_le_k : 2 * (m₂ : ℝ) ≤ k := by
    have : 2 * m₂ ≤ k := by omega
    exact_mod_cast this
  have hc_le : c ≤ 2 * (m₂ : ℝ) / k := by
    rw [div_le_div_iff₀ hkb_pos hk_pos_r]
    nlinarith [Nat.cast_nonneg (α := ℝ) m₂]
  have hinv_m₁ : 1 / Real.sqrt m₁ ≤ Real.sqrt 2 / Real.sqrt k := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hm₁_pos_r) (Real.sqrt_pos.mpr hk_pos_r)]
    have : Real.sqrt k ≤ Real.sqrt 2 * Real.sqrt m₁ := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt hk_le_2m₁
    linarith
  have hsqrt_m₂ : Real.sqrt 2 * Real.sqrt m₂ ≤ Real.sqrt k := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt h2m₂_le_k
  have hm₂_div_sqrtk : (m₂ : ℝ) * Real.sqrt 2 / Real.sqrt k ≤ Real.sqrt m₂ := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hk_pos_r)]
    have hsq : Real.sqrt m₂ * Real.sqrt m₂ = (m₂ : ℝ) := Real.mul_self_sqrt (le_of_lt hm₂_pos_r)
    have hmul := mul_le_mul_of_nonneg_left hsqrt_m₂ (Real.sqrt_nonneg (m₂ : ℝ))
    have heq : (m₂ : ℝ) * Real.sqrt 2 = Real.sqrt m₂ * (Real.sqrt 2 * Real.sqrt m₂) := by
      calc (m₂ : ℝ) * Real.sqrt 2 = (Real.sqrt m₂ * Real.sqrt m₂) * Real.sqrt 2 := by rw [hsq]
        _ = Real.sqrt m₂ * (Real.sqrt 2 * Real.sqrt m₂) := by ring
    linarith
  have hsum_nonneg : 0 ≤ 5 * nuBar ν 0 / Real.sqrt m₁ + 5 * nuBar ν 0 / Real.sqrt m₂ :=
    add_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _))
      (div_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hstep2 : c * (5 * nuBar ν 0 / Real.sqrt m₁ + 5 * nuBar ν 0 / Real.sqrt m₂) ≤
      (2 * (m₂ : ℝ) / k) * (5 * nuBar ν 0 * (Real.sqrt 2 / Real.sqrt k) + 5 * nuBar ν 0 / Real.sqrt m₂) := by
    calc c * (5 * nuBar ν 0 / Real.sqrt m₁ + 5 * nuBar ν 0 / Real.sqrt m₂)
        ≤ (2 * (m₂ : ℝ) / k) * (5 * nuBar ν 0 / Real.sqrt m₁ + 5 * nuBar ν 0 / Real.sqrt m₂) :=
          mul_le_mul_of_nonneg_right hc_le hsum_nonneg
      _ ≤ (2 * (m₂ : ℝ) / k) * (5 * nuBar ν 0 * (Real.sqrt 2 / Real.sqrt k) + 5 * nuBar ν 0 / Real.sqrt m₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) (le_of_lt hk_pos_r))
          have : 5 * nuBar ν 0 / Real.sqrt m₁ = 5 * nuBar ν 0 * (1 / Real.sqrt m₁) := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_left hinv_m₁ (show 0 ≤ 5 * nuBar ν 0 by linarith)]
  have hstep3 : (2 * (m₂ : ℝ) / k) *
      (5 * nuBar ν 0 * (Real.sqrt 2 / Real.sqrt k) + 5 * nuBar ν 0 / Real.sqrt m₂) ≤
      25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b) := by
    rw [← hm₂_cast]
    have hsq : (m₂ : ℝ) / Real.sqrt m₂ = Real.sqrt m₂ := by
      rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hm₂_pos_r))]
      exact (Real.mul_self_sqrt (le_of_lt hm₂_pos_r)).symm
    have hterm1 : (2 * (m₂ : ℝ) / k) * (5 * nuBar ν 0 * (Real.sqrt 2 / Real.sqrt k)) =
        (10 * nuBar ν 0 / k) * ((m₂ : ℝ) * Real.sqrt 2 / Real.sqrt k) := by ring
    have hterm2 : (2 * (m₂ : ℝ) / k) * (5 * nuBar ν 0 / Real.sqrt m₂) =
        (10 * nuBar ν 0 / k) * ((m₂ : ℝ) / Real.sqrt m₂) := by ring
    rw [mul_add, hterm1, hterm2, hsq]
    have h10_nonneg : 0 ≤ 10 * nuBar ν 0 / k := div_nonneg (by linarith) (le_of_lt hk_pos_r)
    have h1 : (10 * nuBar ν 0 / k) * ((m₂ : ℝ) * Real.sqrt 2 / Real.sqrt k) ≤
        (10 * nuBar ν 0 / k) * Real.sqrt m₂ :=
      mul_le_mul_of_nonneg_left hm₂_div_sqrtk h10_nonneg
    have h2 : 0 ≤ 5 * nuBar ν 0 / k * Real.sqrt m₂ :=
      mul_nonneg (div_nonneg (by linarith) (le_of_lt hk_pos_r)) (Real.sqrt_nonneg _)
    have h3 : 10 * nuBar ν 0 / (k : ℝ) * Real.sqrt m₂ + 10 * nuBar ν 0 / (k : ℝ) * Real.sqrt m₂ +
        5 * nuBar ν 0 / (k : ℝ) * Real.sqrt m₂ = 25 * nuBar ν 0 / (k : ℝ) * Real.sqrt m₂ := by ring
    linarith
  exact hstep1.trans (hstep2.trans hstep3)
