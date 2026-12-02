-- Prove2me | solution 1 for MLLangevin.General.variance_estimator_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:54:43.067283+00:00
-- url     : https://prove2.me/submissions/867a0c8a-88bf-4b04-ad54-b4bf80e19fbc

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting
import Theorems.hex_7c.hex_36.Thm_MLLangevin_General_variance_levelG_le
import Theorems.hex_c6.hex_77.Thm_MLLangevin_General_variance_level0_le


namespace MLLangevin.General

lemma levelStep_succ (γ₀ : ℝ) (r : ℕ) : levelStep γ₀ r / 2 = levelStep γ₀ (r + 1) := by
  unfold levelStep; rw [pow_succ, div_div]

lemma levelStep_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (r : ℕ) : 0 < levelStep γ₀ r := by
  unfold levelStep; positivity

lemma levelStep_le {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (r : ℕ) : levelStep γ₀ r ≤ γ₀ := by
  unfold levelStep
  exact div_le_self hγ₀.le (one_le_pow₀ (by norm_num))

lemma geomHorizon_pos {T₀ : ℝ} (hT₀ : 0 < T₀) (𝔞 : ℝ) (r : ℕ) : 0 < geomHorizon T₀ 𝔞 r := by
  unfold geomHorizon; positivity

lemma geomHorizon_anti {T₀ : ℝ} (hT₀ : 0 < T₀) {𝔞 : ℝ} (h𝔞 : 1 ≤ 𝔞) {r R : ℕ} (hr : r ≤ R) :
    geomHorizon T₀ 𝔞 R ≤ geomHorizon T₀ 𝔞 r := by
  unfold geomHorizon
  apply mul_le_mul_of_nonneg_left _ hT₀.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (r : ℝ) ≤ R := by exact_mod_cast hr
  nlinarith

lemma inv_geomHorizon {T₀ : ℝ} (hT₀ : 0 < T₀) (𝔞 : ℝ) (r : ℕ) :
    1 / geomHorizon T₀ 𝔞 r = ((2 : ℝ) ^ ((1 + 𝔞) / 2)) ^ r / T₀ := by
  unfold geomHorizon
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, Real.rpow_neg (by norm_num)]
  field_simp

lemma sum_pow_le_two_mul {ρ : ℝ} (hρ2 : 2 ≤ ρ) (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), ρ ^ r ≤ 2 * ρ ^ R := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 ≤ ρ ^ n := pow_nonneg (by linarith) n
    nlinarith

lemma sum_inv_geomHorizon_le {T₀ : ℝ} (hT₀ : 0 < T₀) {𝔞 : ℝ} (h𝔞 : 1 ≤ 𝔞) (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), 1 / geomHorizon T₀ 𝔞 r
      ≤ 2 * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) / T₀ := by
  simp_rw [inv_geomHorizon hT₀]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hT₀.le
  have hρ2 : 2 ≤ (2 : ℝ) ^ ((1 + 𝔞) / 2) := by
    have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((1 + 𝔞) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa using this
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact sum_pow_le_two_mul hρ2 R

end MLLangevin.General


namespace MLLangevin.General

/-- `Σ_{r<R} (1+r) q^r ≤ (1-q)^{-2}` -/
lemma sum_geom_lin_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (R : ℕ) :
    ∑ r ∈ Finset.range R, q ^ r * (1 + r) ≤ 1 / (1 - q) ^ 2 := by
  have hid : ∀ R : ℕ, (∑ r ∈ Finset.range R, q ^ r * (1 + r)) * (1 - q) ^ 2
      = 1 - ((R : ℝ) + 1) * q ^ R + R * q ^ (R + 1) := by
    intro R
    induction R with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have hq' : 0 < 1 - q := by linarith
  have hpos : 0 < (1 - q) ^ 2 := by positivity
  rw [le_div_iff₀ hpos, hid]
  have : 0 ≤ q ^ R * (((R : ℝ) + 1) - R * q) := by
    apply mul_nonneg (pow_nonneg hq0 R)
    have : (R : ℝ) * q ≤ R := mul_le_of_le_one_right (Nat.cast_nonneg R) hq1.le
    linarith
  nlinarith [pow_succ q R]

lemma sum_geom_lin_le_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (R : ℕ) :
    ∑ r ∈ Finset.range R, q ^ r * (1 + r) ≤ (R : ℝ) ^ 2 := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : q ^ n * (1 + n) ≤ 1 + n := mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq0 hq1)
    push_cast
    nlinarith

lemma one_sub_exp_neg_ge' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have := Real.add_one_le_exp x
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-x) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  nlinarith


/-- the geometric ratio `q = 2^{(1-𝔞)/2}` -/
lemma one_sub_ratio_ge {𝔞 : ℝ} (h1 : 1 ≤ 𝔞) (h2 : 𝔞 ≤ 2) :
    (𝔞 - 1) * Real.log 2 / 4 ≤ 1 - (2 : ℝ) ^ ((1 - 𝔞) / 2) := by
  set x := (𝔞 - 1) * Real.log 2 / 2 with hx
  have hl := Real.log_two_lt_d9
  have hl0 := (Real.log_pos one_lt_two)
  have hx0 : 0 ≤ x := by rw [hx]; apply div_nonneg (mul_nonneg (by linarith) hl0.le); norm_num
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by norm_num)]; nlinarith
  have hq : (2 : ℝ) ^ ((1 - 𝔞) / 2) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos (by norm_num), hx]; congr 1; ring
  rw [hq]
  have := one_sub_exp_neg_ge' hx0 hx1
  have e : (𝔞 - 1) * Real.log 2 / 4 = x / 2 := by rw [hx]; ring
  rw [e]; exact this

lemma sum_ratio_le_minTerm {𝔞 : ℝ} (h1 : 1 ≤ 𝔞) (h2 : 𝔞 ≤ 2) (R : ℕ) :
    ∑ r ∈ Finset.range R, ((2 : ℝ) ^ ((1 - 𝔞) / 2)) ^ r * (1 + r) ≤ 35 * minTerm 𝔞 R := by
  set q := (2 : ℝ) ^ ((1 - 𝔞) / 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hsq := sum_geom_lin_le_sq hq0 hq1 R
  have hR0 : (0 : ℝ) ≤ (R : ℝ) ^ 2 := by positivity
  unfold minTerm
  split_ifs with h
  · linarith
  · have hlt : 1 < 𝔞 := lt_of_le_of_ne h1 (Ne.symm h)
    have hl := Real.log_two_gt_d9
    have hc := one_sub_ratio_ge h1 h2
    have hpos : 0 < (𝔞 - 1) * Real.log 2 / 4 := by
      apply div_pos (mul_pos (by linarith) (Real.log_pos one_lt_two)); norm_num
    have hq1' : q < 1 := by linarith
    have hs := sum_geom_lin_le hq0 hq1' R
    have hb : 1 / (1 - q) ^ 2 ≤ 35 * ((𝔞 - 1) ^ 2)⁻¹ := by
      have hd : ((𝔞 - 1) * Real.log 2 / 4) ^ 2 ≤ (1 - q) ^ 2 := by
        exact pow_le_pow_left₀ hpos.le hc 2
      have hpos2 : 0 < ((𝔞 - 1) * Real.log 2 / 4) ^ 2 := by positivity
      calc 1 / (1 - q) ^ 2 ≤ 1 / ((𝔞 - 1) * Real.log 2 / 4) ^ 2 :=
            one_div_le_one_div_of_le hpos2 hd
        _ = 16 / (Real.log 2) ^ 2 * ((𝔞 - 1) ^ 2)⁻¹ := by
            have : 𝔞 - 1 ≠ 0 := by linarith
            field_simp; ring
        _ ≤ 35 * ((𝔞 - 1) ^ 2)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            nlinarith
    rcases le_total (((𝔞 - 1) ^ 2)⁻¹) ((R : ℝ) ^ 2) with hm | hm
    · rw [min_eq_left hm]; linarith
    · rw [min_eq_right hm]; linarith

end MLLangevin.General


namespace MLLangevin.General

lemma two_rpow_le_three {𝔞 : ℝ} (h2 : 𝔞 ≤ 2) : (2 : ℝ) ^ ((1 + 𝔞) / 2) ≤ 3 := by
  set x := (2 : ℝ) ^ ((1 + 𝔞) / 2)
  have hx0 : 0 ≤ x := by positivity
  have hsq : x ^ 2 = (2 : ℝ) ^ (1 + 𝔞) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]; congr 1; push_cast; ring
  have h8 : (2 : ℝ) ^ (1 + 𝔞) ≤ 2 ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h8' : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  nlinarith

lemma level_ratio_le {γ₀ T₀ 𝔞 : ℝ} (hγ₀ : 0 < γ₀) (hγ₀2 : γ₀ ≤ 1 / 2) (hT₀ : 0 < T₀)
    (h𝔞2 : 𝔞 ≤ 2) (r : ℕ) :
    levelStep γ₀ r ^ 𝔞 * Real.log (1 / levelStep γ₀ r) / geomHorizon T₀ 𝔞 (r + 1)
      ≤ 3 * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ / T₀ * (((2 : ℝ) ^ ((1 - 𝔞) / 2)) ^ r * (1 + r)) := by
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hpow : levelStep γ₀ r ^ 𝔞 = γ₀ ^ 𝔞 / (2 : ℝ) ^ ((r : ℝ) * 𝔞) := by
    unfold levelStep
    rw [Real.div_rpow hγ₀.le h2r.le, Real.rpow_natCast_mul (by norm_num)]
  have hlog : Real.log (1 / levelStep γ₀ r) = Real.log γ₀⁻¹ + r * Real.log 2 := by
    unfold levelStep
    rw [one_div_div, Real.log_div h2r.ne' hγ₀.ne', Real.log_pow, Real.log_inv]; ring
  have hl2 : Real.log 2 ≤ Real.log γ₀⁻¹ := by
    apply Real.log_le_log (by norm_num)
    rw [le_inv_comm₀ (by norm_num) hγ₀]; linarith
  have hl0 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hlog' : Real.log (1 / levelStep γ₀ r) ≤ Real.log γ₀⁻¹ * (1 + r) := by
    rw [hlog]; have : (r : ℝ) * Real.log 2 ≤ r * Real.log γ₀⁻¹ :=
      mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg r)
    linarith
  have hlogpos : 0 ≤ Real.log (1 / levelStep γ₀ r) := by
    rw [hlog]; exact add_nonneg (le_trans hl0 hl2) (mul_nonneg (Nat.cast_nonneg r) hl0)
  have hexp : (2 : ℝ) ^ (-((1 + 𝔞) / 2) * ((r + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ ((r : ℝ) * 𝔞)
      * ((2 : ℝ) ^ ((1 + 𝔞) / 2) * ((2 : ℝ) ^ ((1 - 𝔞) / 2)) ^ r) = 1 := by
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    rw [show -((1 + 𝔞) / 2) * ((r + 1 : ℕ) : ℝ) + (r : ℝ) * 𝔞 + ((1 + 𝔞) / 2 + (1 - 𝔞) / 2 * r)
      = 0 by push_cast; ring]
    simp
  set A := (2 : ℝ) ^ (-((1 + 𝔞) / 2) * ((r + 1 : ℕ) : ℝ))
  set Bp := (2 : ℝ) ^ ((r : ℝ) * 𝔞)
  set ρ := (2 : ℝ) ^ ((1 + 𝔞) / 2)
  set Q := ((2 : ℝ) ^ ((1 - 𝔞) / 2)) ^ r
  have hA : 0 < A := by positivity
  have hB : 0 < Bp := by positivity
  have hρ : 0 < ρ := by positivity
  have hQ : 0 < Q := by positivity
  have hρ3 : ρ ≤ 3 := two_rpow_le_three h𝔞2
  have hgH : geomHorizon T₀ 𝔞 (r + 1) = T₀ * A := rfl
  rw [hpow, hgH]
  have hγa : 0 < γ₀ ^ 𝔞 := Real.rpow_pos_of_pos hγ₀ _
  -- LHS = γ₀^𝔞 * log / T₀ * ρ Q
  have hlhs : γ₀ ^ 𝔞 / Bp * Real.log (1 / levelStep γ₀ r) / (T₀ * A)
      = γ₀ ^ 𝔞 * Real.log (1 / levelStep γ₀ r) / T₀ * (ρ * Q) := by
    have : 1 / (A * Bp) = ρ * Q := by
      rw [div_eq_iff (by positivity)]; linarith [hexp]
    field_simp
    field_simp at this
    nlinarith [this]
  rw [hlhs]
  have hlogg : 0 ≤ Real.log γ₀⁻¹ := le_trans hl0 hl2
  calc γ₀ ^ 𝔞 * Real.log (1 / levelStep γ₀ r) / T₀ * (ρ * Q)
      ≤ γ₀ ^ 𝔞 * (Real.log γ₀⁻¹ * (1 + r)) / T₀ * (3 * Q) := by
        gcongr
    _ = _ := by ring

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ}

lemma eulerChain_zero' {Ω : Type*} (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)) (γ : ℝ)
    (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (ω : Ω) : eulerChain b σ γ x W 0 ω = x := rfl

lemma eulerChain_succ' {Ω : Type*} (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)) (γ : ℝ)
    (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (n : ℕ) (ω : Ω) :
    eulerChain b σ γ x W (n + 1) ω =
      eulerChain b σ γ x W n ω + γ • b (eulerChain b σ γ x W n ω)
        + σ (eulerChain b σ γ x W n ω)
            (W (Real.toNNReal (((n : ℝ) + 1) * γ)) ω - W (Real.toNNReal ((n : ℝ) * γ)) ω) := rfl

lemma measurable_sigma_apply {Ω : Type*} {m : MeasurableSpace Ω} {σ : Rd d → (Rd d →L[ℝ] Rd d)}
    (hσ : Continuous σ) {X V : Ω → Rd d} (hX : Measurable[m] X) (hV : Measurable[m] V) :
    Measurable[m] (fun ω => σ (X ω) (V ω)) := by
  have hc : Continuous (fun p : Rd d × Rd d => σ p.1 p.2) :=
    (hσ.comp continuous_fst).clm_apply continuous_snd
  exact hc.measurable.comp (hX.prodMk hV)

lemma measurable_eulerChain_of {Ω : Type*} {m : MeasurableSpace Ω} {b : Rd d → Rd d}
    {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ) (γ : ℝ) (x : Rd d)
    (W : ℝ≥0 → Ω → Rd d) (n : ℕ)
    (hW : ∀ i ≤ n, Measurable[m] (W (Real.toNNReal ((i : ℝ) * γ)))) :
    Measurable[m] (eulerChain b σ γ x W n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ih' := ih (fun i hi => hW i (by omega))
    have h1 : Measurable[m] (W (Real.toNNReal (((n : ℝ) + 1) * γ))) := by
      have := hW (n + 1) le_rfl
      simpa using this
    have h2 := hW n (by omega)
    have : eulerChain b σ γ x W (n + 1) = fun ω =>
      eulerChain b σ γ x W n ω + γ • b (eulerChain b σ γ x W n ω)
        + σ (eulerChain b σ γ x W n ω)
            (W (Real.toNNReal (((n : ℝ) + 1) * γ)) ω - W (Real.toNNReal ((n : ℝ) * γ)) ω) := rfl
    rw [this]
    exact (ih'.add ((hb.measurable.comp ih').const_smul γ)).add
      (measurable_sigma_apply hσ ih' (h1.sub h2))

/-- The canonical driver on path space. -/
def pathW (d : ℕ) : ℝ≥0 → (ℝ≥0 → Rd d) → Rd d := fun t w => w t

lemma measurable_eulerChain_path {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)}
    (hb : Continuous b) (hσ : Continuous σ) (γ : ℝ) (n : ℕ) :
    Measurable (fun p : Rd d × (ℝ≥0 → Rd d) => eulerChain b σ γ p.1 (pathW d) n p.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hev : ∀ t, Measurable (fun p : Rd d × (ℝ≥0 → Rd d) => p.2 t) :=
      fun t => (measurable_pi_apply t).comp measurable_snd
    have : (fun p : Rd d × (ℝ≥0 → Rd d) => eulerChain b σ γ p.1 (pathW d) (n + 1) p.2) =
      fun p => eulerChain b σ γ p.1 (pathW d) n p.2 + γ • b (eulerChain b σ γ p.1 (pathW d) n p.2)
        + σ (eulerChain b σ γ p.1 (pathW d) n p.2)
            (p.2 (Real.toNNReal (((n : ℝ) + 1) * γ)) - p.2 (Real.toNNReal ((n : ℝ) * γ))) := rfl
    rw [this]
    exact (ih.add ((hb.measurable.comp ih).const_smul γ)).add
      (measurable_sigma_apply hσ ih ((hev _).sub (hev _)))

lemma eulerChain_eq_path {Ω : Type*} (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)) (γ : ℝ)
    (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (n : ℕ) (ω : Ω) :
    eulerChain b σ γ x W n ω = eulerChain b σ γ x (pathW d) n (fun t => W t ω) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eulerChain_succ', eulerChain_succ', ih]; rfl

/-- Shift identity (Markov structure of the scheme). -/
lemma eulerChain_add {Ω : Type*} (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)) {γ : ℝ}
    (hγ : 0 ≤ γ) (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (k m : ℕ) (ω : Ω) :
    eulerChain b σ γ x W (k + m) ω =
      eulerChain b σ γ (eulerChain b σ γ x W k ω)
        (fun t ω => W (Real.toNNReal ((k : ℝ) * γ) + t) ω - W (Real.toNNReal ((k : ℝ) * γ)) ω)
        m ω := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, eulerChain_succ', eulerChain_succ', ih]
    have hk : 0 ≤ (k : ℝ) * γ := mul_nonneg (Nat.cast_nonneg _) hγ
    have e1 : Real.toNNReal ((k : ℝ) * γ) + Real.toNNReal (((m : ℝ) + 1) * γ)
        = Real.toNNReal ((((k + m : ℕ) : ℝ) + 1) * γ) := by
      rw [← Real.toNNReal_add hk (by positivity)]; congr 1; push_cast; ring
    have e2 : Real.toNNReal ((k : ℝ) * γ) + Real.toNNReal ((m : ℝ) * γ)
        = Real.toNNReal (((k + m : ℕ) : ℝ) * γ) := by
      rw [← Real.toNNReal_add hk (by positivity)]; congr 1; push_cast; ring
    rw [e1, e2]
    congr 2
    abel

set_option warn.classDefReducibility false in
/-- the past sigma-algebra at time `t₀` -/
def pastSigma {Ω : Type*} (W : ℝ≥0 → Ω → Rd d) (t₀ : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (t : Set.Iic t₀) => W t ω) inferInstance

lemma pastSigma_le {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → Rd d}
    (hW : ∀ t, Measurable (W t)) (t₀ : ℝ≥0) : pastSigma W t₀ ≤ ‹MeasurableSpace Ω› :=
  (measurable_pi_lambda (fun ω (t : Set.Iic t₀) => W t ω) (fun t => hW t)).comap_le

lemma measurable_past_eval {Ω : Type*} (W : ℝ≥0 → Ω → Rd d) {t₀ t : ℝ≥0} (ht : t ≤ t₀) :
    Measurable[pastSigma W t₀] (W t) := by
  have h1 : Measurable[pastSigma W t₀] (fun ω (t : Set.Iic t₀) => W t ω) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨t, ht⟩ : Set.Iic t₀)).comp h1

lemma measurable_eulerChain_past {Ω : Type*} {b : Rd d → Rd d}
    {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ) {γ : ℝ}
    (hγ : 0 ≤ γ) (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (n : ℕ) {t₀ : ℝ≥0}
    (ht : Real.toNNReal ((n : ℝ) * γ) ≤ t₀) :
    Measurable[pastSigma W t₀] (eulerChain b σ γ x W n) := by
  apply measurable_eulerChain_of hb hσ
  intro i hi
  apply measurable_past_eval
  refine le_trans (Real.toNNReal_le_toNNReal ?_) ht
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hγ

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ}

lemma lipConst_spec {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) :
    0 ≤ lipConst f ∧ ∀ x y, |f x - f y| ≤ lipConst f * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := hf
  have hne : ({K : ℝ | 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * ‖x - y‖} : Set ℝ).Nonempty := by
    refine ⟨K, K.2, fun x y => ?_⟩
    have := hK.dist_le_mul x y
    simpa [Real.dist_eq, dist_eq_norm] using this
  have hbdd : BddBelow ({K : ℝ | 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * ‖x - y‖} : Set ℝ) :=
    ⟨0, fun K hK => hK.1⟩
  refine ⟨le_csInf hne (fun K hK => hK.1), fun x y => ?_⟩
  by_cases hxy : x = y
  · simp [hxy]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : |f x - f y| / ‖x - y‖ ≤ lipConst f := by
    apply le_csInf hne
    intro K hK
    rw [div_le_iff₀ hpos]
    exact hK.2 x y
  rwa [div_le_iff₀ hpos] at this

lemma lipConst_nonneg {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) : 0 ≤ lipConst f :=
  (lipConst_spec hf).1

lemma abs_sub_le_lipConst {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) (x y : Rd d) :
    |f x - f y| ≤ lipConst f * ‖x - y‖ := (lipConst_spec hf).2 x y

lemma lipConst_continuous {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) : Continuous f := by
  obtain ⟨K, hK⟩ := hf; exact hK.continuous

section L2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma integral_sq_eq_lpNorm_sq {u : Ω → ℝ} (hu : MemLp u 2 P) :
    ∫ ω, u ω ^ 2 ∂P = lpNorm u 2 P ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hu.1]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  have hnn : 0 ≤ ∫ ω, |u ω| ^ (2 : ℝ) ∂P := integral_nonneg (fun _ => by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma abs_integral_mul_le_lpNorm {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    |∫ ω, u ω * v ω ∂P| ≤ lpNorm u 2 P * lpNorm v 2 P := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := integral_mul_norm_le_Lp_mul_Lq hpq (by simpa using hu) (by simpa using hv)
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hu.1,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hv.1]
  simp only [ENNReal.toReal_ofNat]
  have e : ∀ w : Ω → ℝ, (∫ a, ‖w a‖ ^ (2:ℝ) ∂P) ^ (1 / (2:ℝ)) = (∫ a, ‖w a‖ ^ (2:ℝ) ∂P) ^ (1 / (2:ℝ)) :=
    fun _ => rfl
  refine le_trans ?_ (h.trans (le_of_eq ?_))
  swap
  · norm_num
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  congr 1; funext ω; simp [abs_mul]

lemma lpNorm_nonneg' (u : Ω → ℝ) : 0 ≤ lpNorm u 2 P := lpNorm_nonneg

/-- variance is at most the second moment around any constant -/
lemma variance_le_lpNorm_sub_sq [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : MemLp A 2 P) (c : ℝ) :
    variance A P ≤ lpNorm (fun ω => A ω - c) 2 P ^ 2 := by
  have h1 : variance A P = variance (fun ω => A ω - c) P :=
    (variance_sub_const hA.1 c).symm
  rw [h1]
  have hm : MemLp (fun ω => A ω - c) 2 P := hA.sub (memLp_const c)
  refine (variance_le_expectation_sq hm.1).trans (le_of_eq ?_)
  rw [← integral_sq_eq_lpNorm_sq hm]
  rfl

lemma lpNorm_sub_integral_sq [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : MemLp A 2 P) :
    lpNorm (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P ^ 2 = variance A P := by
  have hm : MemLp (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P := hA.sub (memLp_const _)
  rw [variance_eq_integral hA.1.aemeasurable, ← integral_sq_eq_lpNorm_sq hm]

lemma lpNorm_sub_integral_le [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : MemLp A 2 P) (c : ℝ) :
    lpNorm (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P ≤ lpNorm (fun ω => A ω - c) 2 P := by
  have h := variance_le_lpNorm_sub_sq hA c
  rw [← lpNorm_sub_integral_sq hA] at h
  exact (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp h

/-- covariance as a centred product -/
lemma covariance_eq_integral_centered_mul [IsProbabilityMeasure P] {A B : Ω → ℝ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    cov[A, B; P] = ∫ ω, (A ω - ∫ ω', A ω' ∂P) * B ω ∂P := by
  rw [covariance]
  have hAc : MemLp (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P := hA.sub (memLp_const _)
  have hi1 : Integrable (fun ω => (A ω - ∫ ω', A ω' ∂P) * B ω) P := hAc.integrable_mul hB
  have hi2 : Integrable (fun ω => (A ω - ∫ ω', A ω' ∂P) * (∫ ω', B ω' ∂P)) P :=
    (hAc.integrable one_le_two).mul_const _
  have : ∀ ω, (A ω - ∫ ω', A ω' ∂P) * (B ω - ∫ ω', B ω' ∂P)
      = (A ω - ∫ ω', A ω' ∂P) * B ω - (A ω - ∫ ω', A ω' ∂P) * (∫ ω', B ω' ∂P) := fun ω => by ring
  simp_rw [this]
  rw [integral_sub hi1 hi2, integral_mul_const, integral_sub (hA.integrable one_le_two)
    (integrable_const _)]
  simp

/-- Cauchy–Schwarz for covariance -/
lemma abs_covariance_le [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P)
    (hB : MemLp B 2 P) (cA cB : ℝ) :
    |cov[A, B; P]| ≤ lpNorm (fun ω => A ω - cA) 2 P * lpNorm (fun ω => B ω - cB) 2 P := by
  rw [covariance]
  refine (abs_integral_mul_le_lpNorm (hA.sub (memLp_const _)) (hB.sub (memLp_const _))).trans ?_
  exact mul_le_mul (lpNorm_sub_integral_le hA cA) (lpNorm_sub_integral_le hB cB) lpNorm_nonneg
    lpNorm_nonneg

end L2

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma lpNorm_le_of_le_mul {P : Measure Ω} {u : Ω → ℝ} {v : Ω → Rd d} {K : ℝ} (hK : 0 ≤ K)
    (hv : MemLp v 2 P) (h : ∀ ω, |u ω| ≤ K * ‖v ω‖) : lpNorm u 2 P ≤ K * lpNorm v 2 P := by
  have hg : MemLp (fun ω => K * ‖v ω‖) 2 P := hv.norm.const_mul K
  refine (lpNorm_mono_real hg (fun ω => by simpa [Real.norm_eq_abs] using h ω)).trans (le_of_eq ?_)
  have : (fun ω => K * ‖v ω‖) = K • (fun ω => ‖v ω‖) := rfl
  rw [this, lpNorm_const_smul, lpNorm_norm hv.1]
  simp [abs_of_nonneg hK]

lemma memLp_of_eLpNorm_le {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] {u : Ω → E}
    (hu : AEStronglyMeasurable u P) {c : ℝ} (h : eLpNorm u 2 P ≤ ENNReal.ofReal c) :
    MemLp u 2 P ∧ lpNorm u 2 P ≤ max c 0 := by
  have hm : MemLp u 2 P := ⟨hu, h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm, ?_⟩
  rw [← toReal_eLpNorm hu]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal'] at this
  exact this

/-- Consequences of (H₄) at one step and one index. -/
lemma H4_consequences {P : Measure Ω} {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)}
    {W : ℝ≥0 → Ω → Rd d} {x₀ : Rd d} {η₀ : ℝ} {c₁ : Rd d → ℝ} {c₄ : ℝ}
    (hH4 : H4 P b σ W x₀ η₀ c₁ c₄) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (n : ℕ)
    (hX : Measurable (eulerChain b σ γ x₀ W n)) :
    MemLp (fun ω => eulerChain b σ γ x₀ W n ω - x₀) 2 P ∧
      lpNorm (fun ω => eulerChain b σ γ x₀ W n ω - x₀) 2 P ≤ c₄ ∧
      eLpNorm (fun ω => c₁ (eulerChain b σ γ x₀ W n ω)) 2 P ≤ ENNReal.ofReal c₄ := by
  obtain ⟨hc₄, h⟩ := hH4
  have h1 := h γ hγ n
  have h2 : eLpNorm (fun ω => eulerChain b σ γ x₀ W n ω - x₀) 2 P ≤ ENNReal.ofReal c₄ :=
    le_trans le_self_add h1
  have h3 : eLpNorm (fun ω => c₁ (eulerChain b σ γ x₀ W n ω)) 2 P ≤ ENNReal.ofReal c₄ :=
    le_trans le_add_self h1
  obtain ⟨hm, hl⟩ := memLp_of_eLpNorm_le (hX.sub measurable_const).aestronglyMeasurable h2
  exact ⟨hm, hl.trans (by simp [hc₄]), h3⟩

/-- `f(X̄_n) ∈ L²` with `‖f(X̄_n) − f(x₀)‖₂ ≤ [f]₁ c₄` under (H₄). -/
lemma memLp_f_chain {P : Measure Ω} [IsFiniteMeasure P] {W : ℝ≥0 → Ω → Rd d} (hWm : ∀ t, Measurable (W t))
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {x₀ : Rd d} {η₀ : ℝ} {c₁ : Rd d → ℝ} {c₄ : ℝ}
    (hH4 : H4 P b σ W x₀ η₀ c₁ c₄) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (n : ℕ) :
    MemLp (fun ω => f (eulerChain b σ γ x₀ W n ω)) 2 P ∧
      lpNorm (fun ω => f (eulerChain b σ γ x₀ W n ω) - f x₀) 2 P ≤ lipConst f * c₄ := by
  have hfc : Continuous f := lipConst_continuous hf
  have hL := lipConst_nonneg hf
  have hXm : Measurable (eulerChain b σ γ x₀ W n) :=
    measurable_eulerChain_of hb hσ γ x₀ W n (fun i _ => hWm _)
  obtain ⟨hmX, hlX, -⟩ := H4_consequences hH4 hγ n hXm
  have hb' : ∀ ω, |f (eulerChain b σ γ x₀ W n ω) - f x₀|
      ≤ lipConst f * ‖eulerChain b σ γ x₀ W n ω - x₀‖ := fun ω => abs_sub_le_lipConst hf _ _
  have h1 : MemLp (fun ω => f (eulerChain b σ γ x₀ W n ω) - f x₀) 2 P := by
    refine MemLp.of_le (hmX.norm.const_mul (lipConst f)) ?_ ?_
    · exact ((hfc.measurable.comp hXm).sub measurable_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun ω => by
        simpa [Real.norm_eq_abs, abs_of_nonneg hL] using hb' ω)
  refine ⟨?_, (lpNorm_le_of_le_mul hL hmX hb').trans (mul_le_mul_of_nonneg_left hlX hL)⟩
  have := h1.add (memLp_const (f x₀))
  convert this using 1
  funext ω; simp

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory

/-- clamp points of the grid inside `[τ, T]` -/
noncomputable def gridPt (γ τ T : ℝ) (k : ℕ) : ℝ := max τ (min T ((k : ℝ) * γ))

lemma gridPt_mono (γ τ T : ℝ) (hγ : 0 ≤ γ) (k : ℕ) : gridPt γ τ T k ≤ gridPt γ τ T (k + 1) := by
  unfold gridPt
  apply max_le_max le_rfl (min_le_min le_rfl _)
  push_cast; nlinarith

lemma gridPt_zero (γ τ T : ℝ) (hτ : 0 ≤ τ) : gridPt γ τ T 0 = τ := by
  unfold gridPt; simp only [Nat.cast_zero, zero_mul]
  exact max_eq_left ((min_le_right _ _).trans hτ)

lemma gridPt_of_le (γ τ T : ℝ) (hτT : τ ≤ T) (k : ℕ) (hk : T ≤ (k : ℝ) * γ) :
    gridPt γ τ T k = T := by
  unfold gridPt; rw [min_eq_left hk, max_eq_right hτT]

lemma floor_eq_on_cell {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (k : ℕ) :
    Set.EqOn (fun s => ⌊s / γ⌋₊) (fun _ => k) (Set.uIoo (gridPt γ τ T k) (gridPt γ τ T (k + 1))) := by
  intro s hs
  rw [Set.uIoo, min_eq_left (gridPt_mono γ τ T hγ.le k),
    max_eq_right (gridPt_mono γ τ T hγ.le k)] at hs
  obtain ⟨h1, h2⟩ := hs
  simp only
  unfold gridPt at h1 h2
  -- s > kγ and s < (k+1)γ
  have hlo : (k : ℝ) * γ ≤ s := by
    by_contra hcon
    push Not at hcon
    -- then min T (kγ) ... s < kγ; need contradiction
    have hs1 : max τ (min T ((k : ℝ) * γ)) < s := h1
    have hTs : T < s ∨ (k : ℝ) * γ ≤ s := by
      rcases le_total T ((k : ℝ) * γ) with h | h
      · rw [min_eq_left h] at hs1; exact Or.inl (lt_of_le_of_lt (le_max_right _ _) hs1)
      · rw [min_eq_right h] at hs1; exact Or.inr (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs1))
    rcases hTs with h | h
    · have : s < max τ (min T (((k + 1 : ℕ) : ℝ) * γ)) := h2
      have : max τ (min T (((k + 1 : ℕ) : ℝ) * γ)) ≤ T := max_le hτT (min_le_left _ _)
      linarith
    · linarith
  have hhi : s < ((k : ℝ) + 1) * γ := by
    have hs2 : s < max τ (min T (((k + 1 : ℕ) : ℝ) * γ)) := h2
    push_cast at hs2
    rcases le_total τ (min T (((k : ℝ) + 1) * γ)) with h | h
    · rw [max_eq_right h] at hs2; exact lt_of_lt_of_le hs2 (min_le_right _ _)
    · rw [max_eq_left h] at hs2
      have : τ ≤ max τ (min T ((k : ℝ) * γ)) := le_max_left _ _
      linarith
  have hs0 : 0 ≤ s / γ := div_nonneg ((by positivity : (0:ℝ) ≤ (k:ℝ) * γ).trans hlo) hγ.le
  rw [Nat.floor_eq_iff hs0]
  constructor
  · rw [le_div_iff₀ hγ]; exact hlo
  · rw [div_lt_iff₀ hγ]; exact hhi

/-- The occupation integral of a grid-indexed function is a weighted finite sum. -/
theorem intervalIntegral_floor_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → E) {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (N : ℕ)
    (hN : T ≤ (N : ℝ) * γ) :
    ∫ s in τ..T, F ⌊s / γ⌋₊ =
      ∑ k ∈ Finset.range N, (gridPt γ τ T (k + 1) - gridPt γ τ T k) • F k := by
  have hcell : ∀ k, ∫ s in gridPt γ τ T k..gridPt γ τ T (k + 1), F ⌊s / γ⌋₊
      = (gridPt γ τ T (k + 1) - gridPt γ τ T k) • F k := by
    intro k
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ => F k)
      (fun s hs => by
        have := floor_eq_on_cell hγ hτ hτT k hs; simp only at this; simp only [this])]
    exact intervalIntegral.integral_const _
  have hint : ∀ k < N, IntervalIntegrable (fun s => F ⌊s / γ⌋₊) volume
      (gridPt γ τ T k) (gridPt γ τ T (k + 1)) := by
    intro k _
    refine (intervalIntegrable_const (c := F k)).congr_uIoo ?_
    intro s hs
    have := floor_eq_on_cell hγ hτ hτT k hs; simp only at this; simp only [this]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [gridPt_zero γ τ T hτ, gridPt_of_le γ τ T hτT N hN] at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl (fun k _ => hcell k)

lemma intervalIntegrable_floor {E : Type*} [NormedAddCommGroup E]
    (F : ℕ → E) {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    IntervalIntegrable (fun s => F ⌊s / γ⌋₊) volume τ T := by
  set N := ⌈T / γ⌉₊
  have hN : T ≤ (N : ℝ) * γ := by
    have := Nat.le_ceil (T / γ)
    rw [div_le_iff₀ hγ] at this; exact this
  have h := IntervalIntegrable.trans_iterate (a := gridPt γ τ T) (n := N)
    (f := fun s => F ⌊s / γ⌋₊) (μ := volume) (fun k _ => by
      refine (intervalIntegrable_const (c := F k)).congr_uIoo ?_
      intro s hs
      have := floor_eq_on_cell hγ hτ hτT k hs; simp only at this; simp only [this])
  rwa [gridPt_zero γ τ T hτ, gridPt_of_le γ τ T hτT N hN] at h

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ}

/-- grid-indexed occupation integrals as finite sums (pointwise in `ω`) -/
lemma occ_eq_sum {Ω : Type*} (F : ℕ → Ω → ℝ) {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) :
    (fun ω => ∫ s in τ..T, F ⌊s / γ⌋₊ ω) = fun ω =>
      ∑ k ∈ Finset.range ⌈T / γ⌉₊, (gridPt γ τ T (k + 1) - gridPt γ τ T k) * F k ω := by
  funext ω
  have hN : T ≤ (⌈T / γ⌉₊ : ℝ) * γ := by
    have := Nat.le_ceil (T / γ); rw [div_le_iff₀ hγ] at this; exact this
  exact intervalIntegral_floor_eq_sum (fun k => F k ω) hγ hτ hτT _ hN

lemma measurable_occ {Ω : Type*} [MeasurableSpace Ω] (F : ℕ → Ω → ℝ) (hF : ∀ k, Measurable (F k))
    {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    Measurable (fun ω => ∫ s in τ..T, F ⌊s / γ⌋₊ ω) := by
  rw [occ_eq_sum F hγ hτ hτT]
  exact Finset.measurable_sum _ fun k _ => (hF k).const_mul _

lemma memLp_occ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (F : ℕ → Ω → ℝ)
    (hF : ∀ k, MemLp (F k) 2 P) {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    MemLp (fun ω => ∫ s in τ..T, F ⌊s / γ⌋₊ ω) 2 P := by
  rw [occ_eq_sum F hγ hτ hτT]
  exact memLp_finsetSum _ fun k _ => (hF k).const_mul _

/-- The level terms only depend on the path of their own driving motion. -/
lemma levelTerm_eq_path {Ω : Type*} (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (x₀ : Rd d) (γ₀ τ : ℝ) (T : ℕ → ℝ) (B : ℕ → ℝ≥0 → Ω → Rd d) (f : Rd d → ℝ) (r : ℕ)
    (ω : Ω) :
    levelTerm b σ x₀ γ₀ τ T B f r ω
      = levelTerm b σ x₀ γ₀ τ T (fun _ => pathW d) f r (fun t => B r t ω) := by
  rcases r with _ | r
  · simp only [levelTerm, eulerChain_eq_path b σ γ₀ x₀ (B 0)]
  · simp only [levelTerm, Gproc, eulerChain_eq_path b σ _ x₀ (B (r + 1))]

lemma measurable_f_chain_path {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)}
    (hb : Continuous b) (hσ : Continuous σ) {f : Rd d → ℝ} (hf : Continuous f) (γ : ℝ)
    (x₀ : Rd d) (n : ℕ) :
    Measurable (fun w : ℝ≥0 → Rd d => f (eulerChain b σ γ x₀ (pathW d) n w)) := by
  have h := measurable_eulerChain_path (d := d) hb hσ γ n
  exact hf.measurable.comp (h.comp (measurable_const.prodMk measurable_id))

lemma measurable_levelTerm_path {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)}
    (hb : Continuous b) (hσ : Continuous σ) {f : Rd d → ℝ} (hf : Continuous f)
    (x₀ : Rd d) {γ₀ τ : ℝ} (hγ₀ : 0 < γ₀) (hτ : 0 ≤ τ) (T : ℕ → ℝ)
    (r : ℕ) (hT : τ ≤ T r) :
    Measurable (levelTerm b σ x₀ γ₀ τ T (fun _ => pathW d) f r) := by
  rcases r with _ | r
  · show Measurable (fun w => (T 0 - τ)⁻¹ *
      ∫ s in τ..T 0, f (eulerChain b σ γ₀ x₀ (pathW d) ⌊s / γ₀⌋₊ w))
    exact (measurable_occ (fun k w => f (eulerChain b σ γ₀ x₀ (pathW d) k w))
      (fun k => measurable_f_chain_path hb hσ hf γ₀ x₀ k) hγ₀ hτ hT).const_mul _
  · have hγ : 0 < levelStep γ₀ r := by unfold levelStep; positivity
    show Measurable (fun w => (T (r + 1) - τ)⁻¹ *
      ∫ s in τ..T (r + 1), Gproc b σ f (levelStep γ₀ r) x₀ (pathW d) s w)
    unfold Gproc
    exact (measurable_occ (fun k w => f (eulerChain b σ (levelStep γ₀ r / 2) x₀ (pathW d) (2 * k) w)
        - f (eulerChain b σ (levelStep γ₀ r) x₀ (pathW d) k w))
      (fun k => (measurable_f_chain_path hb hσ hf _ x₀ _).sub
        (measurable_f_chain_path hb hσ hf _ x₀ _)) hγ hτ hT).const_mul _

lemma memLp_levelTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {B : ℕ → ℝ≥0 → Ω → Rd d} (hWm : ∀ r t, Measurable (B r t))
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {x₀ : Rd d} {η₀ : ℝ} {c₁ : Rd d → ℝ}
    {c₄ : ℝ} (hH4 : ∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄)
    {γ₀ τ : ℝ} (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ η₀) (hτ : 0 ≤ τ) (T : ℕ → ℝ) (r : ℕ) (hT : τ ≤ T r) :
    MemLp (levelTerm b σ x₀ γ₀ τ T B f r) 2 P := by
  have hγr : ∀ r, levelStep γ₀ r ∈ Set.Ioc (0 : ℝ) η₀ := fun r => by
    have := hγ₀.1
    refine ⟨by unfold levelStep; positivity, le_trans ?_ hγ₀.2⟩
    unfold levelStep; exact div_le_self hγ₀.1.le (one_le_pow₀ (by norm_num))
  rcases r with _ | r
  · show MemLp (fun ω => (T 0 - τ)⁻¹ *
      ∫ s in τ..T 0, f (eulerChain b σ γ₀ x₀ (B 0) ⌊s / γ₀⌋₊ ω)) 2 P
    exact (memLp_occ (fun k ω => f (eulerChain b σ γ₀ x₀ (B 0) k ω))
      (fun k => (memLp_f_chain (hWm 0) hb hσ hf (hH4 0) ⟨hγ₀.1, hγ₀.2⟩ k).1)
      hγ₀.1 hτ hT).const_mul _
  · have hγ := hγr r
    have hγ2 : levelStep γ₀ r / 2 ∈ Set.Ioc (0 : ℝ) η₀ :=
      ⟨by linarith [hγ.1], by linarith [hγ.1, hγ.2]⟩
    show MemLp (fun ω => (T (r + 1) - τ)⁻¹ *
      ∫ s in τ..T (r + 1), Gproc b σ f (levelStep γ₀ r) x₀ (B (r + 1)) s ω) 2 P
    unfold Gproc
    exact (memLp_occ (fun k ω => f (eulerChain b σ (levelStep γ₀ r / 2) x₀ (B (r + 1)) (2 * k) ω)
        - f (eulerChain b σ (levelStep γ₀ r) x₀ (B (r + 1)) k ω))
      (fun k => (memLp_f_chain (hWm (r + 1)) hb hσ hf (hH4 (r + 1)) hγ2 _).1.sub
        (memLp_f_chain (hWm (r + 1)) hb hσ hf (hH4 (r + 1)) hγ _).1) hγ.1 hτ
      hT).const_mul _

/-- Variance decomposition of the multilevel estimator (independent levels). -/
theorem variance_estimator_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℕ → ℝ≥0 → Ω → Rd d)
    (hWm : ∀ r t, Measurable (B r t))
    (hind : iIndepFun (fun r ω => fun t => B r t ω) P)
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {x₀ : Rd d} {η₀ : ℝ} {c₁ : Rd d → ℝ}
    {c₄ : ℝ} (hH4 : ∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄)
    {γ₀ τ : ℝ} (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ η₀) (hτ : 0 ≤ τ) (T : ℕ → ℝ) (R : ℕ)
    (hT : ∀ r ≤ R, τ ≤ T r) :
    MemLp (estimator b σ x₀ γ₀ R τ T B f) 2 P ∧
    variance (estimator b σ x₀ γ₀ R τ T B f) P
      = ∑ r ∈ Finset.range (R + 1), variance (levelTerm b σ x₀ γ₀ τ T B f r) P := by
  have hmem : ∀ r ∈ Finset.range (R + 1), MemLp (levelTerm b σ x₀ γ₀ τ T B f r) 2 P :=
    fun r hr => memLp_levelTerm hWm hb hσ hf hH4 hγ₀ hτ T r
      (hT r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  have hest : estimator b σ x₀ γ₀ R τ T B f
      = ∑ r ∈ Finset.range (R + 1), levelTerm b σ x₀ γ₀ τ T B f r := by
    funext ω; simp [estimator, Finset.sum_apply]
  rw [hest]
  refine ⟨memLp_finsetSum' _ hmem, ?_⟩
  have hfc : Continuous f := lipConst_continuous hf
  refine IndepFun.variance_sum hmem ?_
  intro i hi j hj hij
  have hi' := hT i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hj' := hT j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have h := (hind.indepFun hij).comp (measurable_levelTerm_path hb hσ hfc x₀ hγ₀.1 hτ T i hi')
    (measurable_levelTerm_path hb hσ hfc x₀ hγ₀.1 hτ T j hj')
  convert h using 1
  · funext ω; exact levelTerm_eq_path b σ x₀ γ₀ τ T B f i ω
  · funext ω; exact levelTerm_eq_path b σ x₀ γ₀ τ T B f j ω

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ}

lemma variance_le_of_evariance_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : evariance X P ≤ ENNReal.ofReal c) : variance X P ≤ c := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hc] at this

/-- Variance of the multilevel estimator (Proposition 3.3 with `τ ≥ 0`, explicit constant). -/
theorem variance_estimator_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℕ → ℝ≥0 → Ω → Rd d)
    (hB : ∀ r, EthierKurtz.IsStandardBrownian P (B r))
    (hind : iIndepFun (fun r ω => fun t => B r t ω) P)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₄ : ℝ)
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞 ∧ 𝔞 ≤ 2) (hη₀ : η₀ ≤ 1 / 2)
    (hH1 : ∀ r, H1 P b σ (B r) f πγ α η₀ c₁) (hH2 : ∀ r, H2 P b σ (B r) x₀ η₀ 𝔞 c₂)
    (hH4 : ∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ η₀) (hαγ : α * γ₀ ≤ 1) (R : ℕ) (τ T₀ : ℝ) (hτ : 0 ≤ τ)
    (hT₀ : 0 < T₀) (hτR : 2 * τ ≤ geomHorizon T₀ 𝔞 R) :
    MemLp (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) 2 P ∧
      variance (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) P
        ≤ 10000 * lipConst f ^ 2 / (α * T₀)
          * (c₄ ^ 2 + max (c₂ ^ 2) (c₂ * c₄) * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ * minTerm 𝔞 R) := by
  obtain ⟨Kb, hKb⟩ := hb
  obtain ⟨Kσ, hKσ⟩ := hσ
  set T := geomHorizon T₀ 𝔞 with hTdef
  set L := lipConst f with hL
  set D := max (c₂ ^ 2) (c₂ * c₄) with hD
  set ℓ := Real.log γ₀⁻¹ with hℓ
  have hL0 : 0 ≤ L := lipConst_nonneg hf
  have hD0 : 0 ≤ D := le_trans (sq_nonneg c₂) (le_max_left _ _)
  have hγle : γ₀ ≤ 1 / 2 := hγ₀.2.trans hη₀
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_inv_comm₀ (by norm_num) hγ₀.1]; linarith)
  have hγa : 0 ≤ γ₀ ^ 𝔞 := Real.rpow_nonneg hγ₀.1.le _
  have hTpos : ∀ r, 0 < T r := fun r => geomHorizon_pos hT₀ 𝔞 r
  have hτT : ∀ r ≤ R, τ ≤ T r / 2 := fun r hr => by
    have := geomHorizon_anti hT₀ h𝔞.1 hr; simp only [hTdef]; linarith
  have hτT' : ∀ r ≤ R, τ ≤ T r := fun r hr => by have := hτT r hr; have := hTpos r; linarith
  obtain ⟨hmem, hvar⟩ := variance_estimator_eq P B (fun r => (hB r).1) hind hKb.continuous
    hKσ.continuous hf hH4 hγ₀ hτ T R hτT'
  refine ⟨hmem, ?_⟩
  rw [hvar, Finset.sum_range_succ']
  have hT0 : T 0 = T₀ := by simp [hTdef, geomHorizon]
  -- level 0
  have hv0 : variance (levelTerm b σ x₀ γ₀ τ T B f 0) P ≤ 8 * L ^ 2 * c₄ ^ 2 / (α * T₀) := by
    have h := variance_level0_le P (B 0) (hB 0) b σ ⟨Kb, hKb⟩ ⟨Kσ, hKσ⟩ f hf πγ α η₀ x₀ c₁ c₄ hα
      (hH1 0) (hH4 0) τ (T 0) hτ (by have := hτT 0 (Nat.zero_le _); have := hTpos 0; linarith)
      γ₀ ⟨hγ₀.1, hγ₀.2⟩ hαγ
    have hτ0 := hτT 0 (Nat.zero_le _)
    have hlt : levelTerm b σ x₀ γ₀ τ T B f 0
        = fun ω => (T 0 - τ)⁻¹ * ∫ s in τ..T 0, f (eulerChain b σ γ₀ x₀ (B 0) ⌊s / γ₀⌋₊ ω) := rfl
    rw [hlt, hT0]
    rw [hT0] at h hτ0
    have hpos : 0 < α * (T₀ - τ) := mul_pos hα (by linarith)
    refine (variance_le_of_evariance_le (by positivity) h).trans ?_
    rw [div_le_div_iff₀ hpos (mul_pos hα hT₀)]
    have : 0 ≤ L ^ 2 * c₄ ^ 2 * α := by positivity
    nlinarith
  -- level r+1
  set Q := (2 : ℝ) ^ ((1 - 𝔞) / 2) with hQ
  have hvs : ∀ r ∈ Finset.range R, variance (levelTerm b σ x₀ γ₀ τ T B f (r + 1)) P
      ≤ 96 * Real.exp 1 * α⁻¹ * D * L ^ 2 * (γ₀ ^ 𝔞 * ℓ / T₀) * (Q ^ r * (1 + r)) := by
    intro r hr
    have hr' : r + 1 ≤ R := Finset.mem_range.mp hr
    have hγr : levelStep γ₀ r ∈ Set.Ioc (0 : ℝ) η₀ :=
      ⟨levelStep_pos hγ₀.1 r, (levelStep_le hγ₀.1 r).trans hγ₀.2⟩
    have hτr := hτT (r + 1) hr'
    have hTr := hTpos (r + 1)
    have h := variance_levelG_le P (B (r + 1)) (hB (r + 1)) b σ ⟨Kb, hKb⟩ ⟨Kσ, hKσ⟩ f hf πγ α 𝔞
      η₀ x₀ c₁ c₂ c₄ hα h𝔞 (hH1 (r + 1)) (hH2 (r + 1)) (hH4 (r + 1)) τ (T (r + 1)) hτ
      (by linarith) (levelStep γ₀ r) hγr
      ((mul_le_mul_of_nonneg_left (levelStep_le hγ₀.1 r) hα.le).trans hαγ)
      ((levelStep_le hγ₀.1 r).trans hγle)
    set X := levelStep γ₀ r ^ 𝔞 * Real.log (1 / levelStep γ₀ r) with hX
    have hX0 : 0 ≤ X := by
      have : 0 ≤ Real.log (1 / levelStep γ₀ r) := by
        apply Real.log_nonneg; rw [le_div_iff₀ hγr.1]; linarith [(levelStep_le hγ₀.1 r), hγle]
      exact mul_nonneg (Real.rpow_nonneg hγr.1.le _) this
    have hC0 : 0 ≤ 16 * Real.exp 1 * α⁻¹ * D * L ^ 2 := by
      have := Real.exp_pos 1; have := inv_pos.mpr hα; positivity
    have e1 : 16 * Real.exp 1 * α⁻¹ * D * L ^ 2 / (T (r + 1) - τ) * levelStep γ₀ r ^ 𝔞
        * Real.log (1 / levelStep γ₀ r) = 16 * Real.exp 1 * α⁻¹ * D * L ^ 2 * (X / (T (r + 1) - τ)) := by
      rw [hX]; ring
    rw [e1] at h
    have hb0 : 0 ≤ 16 * Real.exp 1 * α⁻¹ * D * L ^ 2 * (X / (T (r + 1) - τ)) :=
      mul_nonneg hC0 (div_nonneg hX0 (by linarith))
    refine (variance_le_of_evariance_le hb0 h).trans ?_
    have hXT : X / (T (r + 1) - τ) ≤ 2 * (X / T (r + 1)) := by
      rw [div_le_iff₀ (by linarith), mul_comm 2, mul_assoc, div_mul_eq_mul_div,
        le_div_iff₀ hTr]
      nlinarith
    have hrat := level_ratio_le hγ₀.1 hγle hT₀ h𝔞.2 r
    have hrat' : X / T (r + 1) ≤ 3 * γ₀ ^ 𝔞 * ℓ / T₀ * (Q ^ r * (1 + r)) := hrat
    calc 16 * Real.exp 1 * α⁻¹ * D * L ^ 2 * (X / (T (r + 1) - τ))
        ≤ 16 * Real.exp 1 * α⁻¹ * D * L ^ 2 * (2 * (3 * γ₀ ^ 𝔞 * ℓ / T₀ * (Q ^ r * (1 + r)))) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          linarith
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hvs
  rw [← Finset.mul_sum] at hsum
  have hgeo := sum_ratio_le_minTerm h𝔞.1 h𝔞.2 R
  have hK : 0 ≤ 96 * Real.exp 1 * α⁻¹ * D * L ^ 2 * (γ₀ ^ 𝔞 * ℓ / T₀) := by
    have := Real.exp_pos 1; have := inv_pos.mpr hα; positivity
  have hsum2 : ∑ r ∈ Finset.range R, variance (levelTerm b σ x₀ γ₀ τ T B f (r + 1)) P
      ≤ 96 * Real.exp 1 * α⁻¹ * D * L ^ 2 * (γ₀ ^ 𝔞 * ℓ / T₀) * (35 * minTerm 𝔞 R) :=
    hsum.trans (mul_le_mul_of_nonneg_left hgeo hK)
  have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hm0 : 0 ≤ minTerm 𝔞 R := by
    unfold minTerm; split_ifs
    · positivity
    · exact le_min (by positivity) (by positivity)
  -- final arithmetic
  have hαT : 0 < α * T₀ := mul_pos hα hT₀
  have hfin1 : 96 * Real.exp 1 * α⁻¹ * D * L ^ 2 * (γ₀ ^ 𝔞 * ℓ / T₀) * (35 * minTerm 𝔞 R)
      = (96 * 35 * Real.exp 1) * (L ^ 2 / (α * T₀) * (D * γ₀ ^ 𝔞 * ℓ * minTerm 𝔞 R)) := by
    field_simp
  have hfin2 : 8 * L ^ 2 * c₄ ^ 2 / (α * T₀) = 8 * (L ^ 2 / (α * T₀) * c₄ ^ 2) := by ring
  have hY : 0 ≤ L ^ 2 / (α * T₀) * (D * γ₀ ^ 𝔞 * ℓ * minTerm 𝔞 R) := by positivity
  have hZ : 0 ≤ L ^ 2 / (α * T₀) * c₄ ^ 2 := by positivity
  have hgoal : 10000 * L ^ 2 / (α * T₀) * (c₄ ^ 2 + D * γ₀ ^ 𝔞 * ℓ * minTerm 𝔞 R)
      = 10000 * (L ^ 2 / (α * T₀) * c₄ ^ 2)
        + 10000 * (L ^ 2 / (α * T₀) * (D * γ₀ ^ 𝔞 * ℓ * minTerm 𝔞 R)) := by ring
  rw [hgoal]
  rw [hfin1] at hsum2
  rw [hfin2] at hv0
  have h96 : 96 * 35 * Real.exp 1 ≤ 10000 := by linarith
  nlinarith

end MLLangevin.General


open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℕ → ℝ≥0 → Ω → Rd d)
    (hB : ∀ r, EthierKurtz.IsStandardBrownian P (B r))
    (hind : iIndepFun (fun r ω => fun t => B r t ω) P)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₄ : ℝ)
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞 ∧ 𝔞 ≤ 2) (hη₀ : η₀ ≤ 1 / 2)
    (hH1 : ∀ r, H1 P b σ (B r) f πγ α η₀ c₁) (hH2 : ∀ r, H2 P b σ (B r) x₀ η₀ 𝔞 c₂)
    (hH4 : ∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ η₀) (hαγ : α * γ₀ ≤ 1) (R : ℕ) (τ T₀ : ℝ) (hτ : 0 ≤ τ)
    (hT₀ : 0 < T₀) (hτR : 2 * τ ≤ geomHorizon T₀ 𝔞 R) :
    MemLp (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) 2 P ∧
      variance (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) P
        ≤ 10000 * lipConst f ^ 2 / (α * T₀)
          * (c₄ ^ 2 + max (c₂ ^ 2) (c₂ * c₄) * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ * minTerm 𝔞 R) :=
  variance_estimator_le P B hB hind b σ hb hσ f hf πγ α 𝔞 η₀ x₀ c₁ c₂ c₄ hα h𝔞 hη₀ hH1 hH2 hH4 γ₀ hγ₀ hαγ R τ T₀ hτ hT₀ hτR
