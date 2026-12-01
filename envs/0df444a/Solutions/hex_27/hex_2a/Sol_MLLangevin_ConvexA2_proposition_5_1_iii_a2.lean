-- Prove2me | solution 1 for MLLangevin.ConvexA2.proposition_5_1_iii_a2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:56:48.51768+00:00
-- url     : https://prove2.me/submissions/84eccc06-89be-4ee3-94af-fe993b037bce

import Mathlib
import Definitions.hex_5e.hex_09.Def_MLLangevin_ConvexA2_Multilevel
import Definitions.hex_cb.hex_39.Def_MLLangevin_ConvexA2_DriftNorms
import Theorems.hex_68.hex_56.Thm_MLLangevin_ConvexA2_confluence_canonical
import Theorems.hex_d1.hex_10.Thm_MLLangevin_ConvexA2_brownian_grid_increments_iid

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA2

theorem eulerChain_eq_eulerSeq {Ω : Type*} {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)
    (x : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (n : ℕ) (ω : Ω) :
    eulerChain b σ h x W n ω = eulerSeq b σ h x
      (fun k => W (((k + 1 : ℕ) : ℝ) * h).toNNReal ω - W (((k : ℕ) : ℝ) * h).toNNReal ω) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eulerChain]; dsimp only; rw [ih]; rfl

theorem incr_pair {Ω : Type*} {d : ℕ} (W : ℝ≥0 → Ω → SDEState d) (γ : ℝ) (ω : Ω) (k : ℕ) :
    W (((k + 1 : ℕ) : ℝ) * γ).toNNReal ω - W (((k : ℕ) : ℝ) * γ).toNNReal ω
      = (W (((2 * k + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω - W (((2 * k : ℕ) : ℝ) * (γ / 2)).toNNReal ω)
        + (W (((2 * k + 1 + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω
          - W (((2 * k + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω) := by
  have e1 : ((k + 1 : ℕ) : ℝ) * γ = ((2 * k + 1 + 1 : ℕ) : ℝ) * (γ / 2) := by push_cast; ring
  have e2 : ((k : ℕ) : ℝ) * γ = ((2 * k : ℕ) : ℝ) * (γ / 2) := by push_cast; ring
  rw [e1, e2]; abel

theorem eLpNorm_two_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    (f : α → SDEState d) (M : ℝ) (hM : 0 ≤ M)
    (h : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ ≤ ENNReal.ofReal M) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have e : ∀ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖f x‖ ^ 2) := fun x => by
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num)]
    norm_cast
  simp_rw [e]
  calc (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal)
      ≤ (ENNReal.ofReal M) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt M) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num), Real.sqrt_eq_rpow]
        norm_num

theorem measurable_eulerSeq_z' {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ) (hb : Measurable b)
    (x : SDEState d) (n : ℕ) : Measurable (fun z : ℕ → SDEState d => eulerSeq b σ h x z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    show Measurable (fun z : ℕ → SDEState d => eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n)
      + σ • z n)
    exact (ih.add ((hb.comp ih).const_smul h)).add ((measurable_pi_apply n).const_smul σ)

theorem c2_const_le {d : ℕ} (b : SDEState d → SDEState d) (L α σ : ℝ) (hα : 0 < α) (hαL : α ≤ L)
    (hσ : 0 < σ) (hd : 0 < d) (x₀ : SDEState d) :
    2 / α * (5 * L ^ 2 / (16 * α) * (4 * ‖b x₀‖ ^ 2 + 4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2
        + 4 * L ^ 2 * σ ^ 2 * d / α) + σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8)
      ≤ 10 * ((L / α) ^ 4 * ‖b x₀‖ ^ 2 + A1 b σ α L * ‖b x₀‖ + A2 b σ α L * d) := by
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hgn : 0 ≤ gradNorm b := Real.iSup_nonneg fun _ => Real.sqrt_nonneg _
  have hlap : 0 ≤ lapNormSq b := Real.iSup_nonneg fun _ => sq_nonneg _
  have hA1 : 0 ≤ A1 b σ α L * ‖b x₀‖ := by
    unfold A1
    have h1 : 0 ≤ α ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hα.le _
    have h2 : 0 ≤ α ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hα.le _
    positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hA2 : σ ^ 4 / α ^ 2 * lapNormSq b + 2 * L ^ 4 * σ ^ 2 / α ^ 3 * d ≤ A2 b σ α L * d := by
    unfold A2
    have hmid : 0 ≤ L * gradNorm b * σ ^ 2 * (Real.sqrt d)⁻¹ * (α ^ (-(1 / 2 : ℝ)) + α⁻¹) := by
      have : 0 ≤ α ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hα.le _
      positivity
    have e : σ ^ 4 / α ^ 2 * lapNormSq b * (d : ℝ)⁻¹ * d = σ ^ 4 / α ^ 2 * lapNormSq b := by
      field_simp
    nlinarith
  set u := L / α with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hα]; linarith
  have hB := sq_nonneg ‖b x₀‖
  have t1 : 2 / α * (5 * L ^ 2 / (16 * α) * (4 * ‖b x₀‖ ^ 2)) ≤ 5 / 2 * (u ^ 4 * ‖b x₀‖ ^ 2) := by
    have : 2 / α * (5 * L ^ 2 / (16 * α) * (4 * ‖b x₀‖ ^ 2)) = 5 / 2 * (u ^ 2 * ‖b x₀‖ ^ 2) := by
      rw [hu]; field_simp; ring
    rw [this]
    have h1u : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have : u ^ 2 ≤ u ^ 4 := by nlinarith [sq_nonneg u]
    nlinarith
  have t2 : 2 / α * (5 * L ^ 2 / (16 * α) * (4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2))
      = 5 / 2 * (u ^ 4 * ‖b x₀‖ ^ 2) := by rw [hu]; field_simp; try ring
  have t3 : 2 / α * (5 * L ^ 2 / (16 * α) * (4 * L ^ 2 * σ ^ 2 * d / α))
      = 5 / 4 * (2 * L ^ 4 * σ ^ 2 / α ^ 3 * d) := by field_simp; try ring
  have t4 : 2 / α * (σ ^ 4 * lapNormSq b / (16 * α)) = 1 / 8 * (σ ^ 4 / α ^ 2 * lapNormSq b) := by
    field_simp; ring
  have t5 : 2 / α * (L ^ 2 * σ ^ 2 * d / 8) ≤ 1 / 8 * (2 * L ^ 4 * σ ^ 2 / α ^ 3 * d) := by
    have e1 : 2 / α * (L ^ 2 * σ ^ 2 * d / 8) = 1 / 8 * (2 * L ^ 4 * σ ^ 2 / α ^ 3 * d) * (α ^ 2 / L ^ 2) := by
      field_simp; try ring
    rw [e1]
    have : α ^ 2 / L ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have : 0 ≤ 1 / 8 * (2 * L ^ 4 * σ ^ 2 / α ^ 3 * d) := by positivity
    nlinarith
  have hsplit : 2 / α * (5 * L ^ 2 / (16 * α) * (4 * ‖b x₀‖ ^ 2 + 4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2
        + 4 * L ^ 2 * σ ^ 2 * d / α) + σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8)
      = 2 / α * (5 * L ^ 2 / (16 * α) * (4 * ‖b x₀‖ ^ 2))
        + 2 / α * (5 * L ^ 2 / (16 * α) * (4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2))
        + 2 / α * (5 * L ^ 2 / (16 * α) * (4 * L ^ 2 * σ ^ 2 * d / α))
        + 2 / α * (σ ^ 4 * lapNormSq b / (16 * α)) + 2 / α * (L ^ 2 * σ ^ 2 * d / 8) := by ring
  rw [hsplit, t2, t3, t4]
  have : 0 ≤ σ ^ 4 / α ^ 2 * lapNormSq b := by positivity
  have : 0 ≤ 2 * L ^ 4 * σ ^ 2 / α ^ 3 * d := by positivity
  have : 0 ≤ u ^ 4 * ‖b x₀‖ ^ 2 := by positivity
  linarith


end MLLangevin.ConvexA2

open MLLangevin.ConvexA2

theorem solution :
    ∃ cu : ℝ, ∀ {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℕ → ℝ≥0 → Ω → SDEState d), (∀ r, IsStandardBrownian P (B r)) →
      ∀ (b : SDEState d → SDEState d) (L α σ : ℝ),
      (∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) → MLLangevin.ConvexA1.CondC b α → 0 < α → α ≤ L → C2Bounded b → 0 < σ →
      0 < d → ∀ x₀ : SDEState d,
        ∃ c₂ : ℝ, (∀ η₀ : ℝ, η₀ < min (α / (2 * L ^ 2)) 1 → H2 P b σ B x₀ η₀ 2 c₂) ∧
          c₂ ^ 2 ≤ cu * ((L / α) ^ 4 * ‖b x₀‖ ^ 2 + A1 b σ α L * ‖b x₀‖ + A2 b σ α L * d) := by
  refine ⟨10, ?_⟩
  intro d Ω _ P _ B hB b L α σ hLip hC hα hαL hb2 hσ hd x₀
  set RHS := (L / α) ^ 4 * ‖b x₀‖ ^ 2 + A1 b σ α L * ‖b x₀‖ + A2 b σ α L * d with hRHS
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set K := 2 / α * (5 * L ^ 2 / (16 * α) * (4 * ‖b x₀‖ ^ 2 + 4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2
        + 4 * L ^ 2 * σ ^ 2 * d / α) + σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8)
    with hK
  have hKle : K ≤ 10 * RHS := c2_const_le b L α σ hα hαL hσ hd x₀
  have hlap : 0 ≤ lapNormSq b := Real.iSup_nonneg fun _ => sq_nonneg _
  have hKpos : 0 < K := by
    have : 0 < L ^ 2 * σ ^ 2 * d / 8 := by positivity
    have : 0 ≤ 5 * L ^ 2 / (16 * α) * (4 * ‖b x₀‖ ^ 2 + 4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2
        + 4 * L ^ 2 * σ ^ 2 * d / α) := by positivity
    have : 0 ≤ σ ^ 4 * lapNormSq b / (16 * α) := by positivity
    rw [hK]; positivity
  refine ⟨Real.sqrt (10 * RHS), fun η₀ hη₀ => ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
  swap
  · rw [Real.sq_sqrt (by linarith)]
  intro r γ hγ hγη n
  have hγα : γ ≤ α / L ^ 2 := by
    have : γ < α / (2 * L ^ 2) := lt_of_le_of_lt hγη (lt_of_lt_of_le hη₀ (min_le_left _ _))
    have : α / (2 * L ^ 2) ≤ α / L ^ 2 := by
      apply div_le_div_of_nonneg_left hα.le (by positivity); nlinarith
    linarith
  have hbm : Measurable b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) (fun x y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL.le]; exact hLip x y)).continuous.measurable
  set I : Ω → ℕ → SDEState d := fun ω k =>
    B r (((k + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω - B r (((k : ℕ) : ℝ) * (γ / 2)).toNNReal ω with hI
  set F : (ℕ → SDEState d) → SDEState d := fun z =>
    eulerSeq b σ γ x₀ (fun k => z (2 * k) + z (2 * k + 1)) n - eulerSeq b σ (γ / 2) x₀ z (2 * n)
    with hF
  have hfun : (fun ω => eulerChain b σ γ x₀ (B r) n ω - eulerChain b σ (γ / 2) x₀ (B r) (2 * n) ω)
      = F ∘ I := by
    funext ω
    simp only [Function.comp_apply, hF, hI]
    rw [eulerChain_eq_eulerSeq, eulerChain_eq_eulerSeq]
    congr 2
    funext k
    rw [incr_pair (B r) γ ω k]
  have hImeas : Measurable I := by
    refine measurable_pi_lambda _ fun k => ?_
    exact ((hB r).1 _).sub ((hB r).1 _)
  have hpair : Measurable (fun z : ℕ → SDEState d => fun k => z (2 * k) + z (2 * k + 1)) :=
    measurable_pi_lambda _ fun k => (measurable_pi_apply _).add (measurable_pi_apply _)
  have hFm : Measurable F :=
    ((measurable_eulerSeq_z' b σ γ hbm x₀ n).comp hpair).sub (measurable_eulerSeq_z' b σ (γ / 2) hbm x₀ _)
  have hlaw : P.map I = noiseLaw d (γ / 2) :=
    brownian_grid_increments_iid P (B r) (hB r) (γ / 2) (by linarith)
  rw [hfun, ← eLpNorm_map_measure hFm.aestronglyMeasurable hImeas.aemeasurable, hlaw]
  have hconf := confluence_canonical (σ := σ) hLip hC hα hαL hb2 hγ hγα x₀ x₀ n
  set M := 2 * γ ^ 2 / α * ((L ^ 2 / (4 * α) + γ * L ^ 2 / 16) * (2 * ‖b x₀‖ ^ 2
          + 2 * L ^ 2 * (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8)) with hM
  have hMK : M ≤ γ ^ 2 * K := by
    have hc1 : L ^ 2 / (4 * α) + γ * L ^ 2 / 16 ≤ 5 * L ^ 2 / (16 * α) := by
      have : γ * L ^ 2 ≤ α := by rw [le_div_iff₀ (by positivity)] at hγα; linarith
      have : α ≤ L ^ 2 / α := by rw [le_div_iff₀ hα]; nlinarith
      have e : 5 * L ^ 2 / (16 * α) = L ^ 2 / (4 * α) + (L ^ 2 / α) / 16 := by field_simp; ring
      rw [e]; linarith
    have hbr : 2 * ‖b x₀‖ ^ 2 + 2 * L ^ 2 * (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        + 2 * σ ^ 2 * d / α)) = 4 * ‖b x₀‖ ^ 2 + 4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2
        + 4 * L ^ 2 * σ ^ 2 * d / α := by
      rw [sub_self, norm_zero]; field_simp; ring
    rw [hM, hbr, hK]
    have h0 : 0 ≤ 4 * ‖b x₀‖ ^ 2 + 4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2 + 4 * L ^ 2 * σ ^ 2 * d / α := by
      positivity
    calc 2 * γ ^ 2 / α * ((L ^ 2 / (4 * α) + γ * L ^ 2 / 16) * (4 * ‖b x₀‖ ^ 2
          + 4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2 + 4 * L ^ 2 * σ ^ 2 * d / α)
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8))
        ≤ 2 * γ ^ 2 / α * (5 * L ^ 2 / (16 * α) * (4 * ‖b x₀‖ ^ 2
          + 4 * L ^ 2 * ‖b x₀‖ ^ 2 / α ^ 2 + 4 * L ^ 2 * σ ^ 2 * d / α)
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8)) := by gcongr
      _ = _ := by ring
  have hM0 : 0 ≤ M := by
    have : 0 ≤ γ * L ^ 2 / 16 := by positivity
    rw [hM]; positivity
  refine (eLpNorm_two_le_of_lintegral F M hM0 hconf).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  calc Real.sqrt M ≤ Real.sqrt (γ ^ 2 * (10 * RHS)) :=
        Real.sqrt_le_sqrt (hMK.trans (mul_le_mul_of_nonneg_left hKle (sq_nonneg γ)))
    _ = Real.sqrt (10 * RHS) * γ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hγ.le, mul_comm]


