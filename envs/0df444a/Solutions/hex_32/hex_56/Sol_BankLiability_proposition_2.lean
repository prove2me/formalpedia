-- Prove2me | solution 1 for BankLiability.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T12:42:30.904756+00:00
-- url     : https://prove2.me/submissions/2d941482-db22-427b-bbd7-1d0b9ad582d4

import Mathlib
import Definitions.hex_d7.hex_20.Def_BankLiability_Params
import Definitions.hex_d4.hex_e9.Def_BankLiability_lam
import Definitions.hex_4f.hex_1d.Def_BankLiability_Model
import Definitions.hex_50.hex_1b.Def_BankLiability_ClosedForms

open BankLiability

lemma bl2_lam_pos (P : Params) : 0 < lam P := by
  have hs := P.sigma_pos
  have hr := P.r_pos
  unfold lam
  simp only
  have ha : 0 < P.sigma ^ 2 / 2 := by positivity
  apply div_pos _ (by positivity)
  set b := P.sigma ^ 2 / 2 - (P.r - P.delta)
  have h1 : b ^ 2 < b ^ 2 + 4 * (P.sigma ^ 2 / 2) * P.r := by nlinarith
  have h2 : |b| < Real.sqrt (b ^ 2 + 4 * (P.sigma ^ 2 / 2) * P.r) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  linarith [le_abs_self b]

noncomputable def bA (P : Params) : ℝ := P.tau * (1 + lam P) / ((1 - P.tau) * lam P)
noncomputable def bH (P : Params) : ℝ := (1 - P.beta) * P.eta / P.r
noncomputable def bK (P : Params) : ℝ := (1 - P.omega) * (P.alpha - P.beta)
noncomputable def bM (P : Params) : ℝ := P.beta + bK P
noncomputable def bAA (P : Params) : ℝ := bA P + bH P
noncomputable def bys (P : Params) : ℝ := statePrice P ^ (1 / lam P)
noncomputable def bfs (P : Params) : ℝ :=
  1 + bys P * (bAA P - (bAA P + bM P) * statePrice P)
noncomputable def bB (P : Params) (x : ℝ) : ℝ :=
  (P.alpha - P.beta - bH P) * x + bK P * (x * x ^ lam P / (1 - x ^ lam P))
noncomputable def bHf (P : Params) (x y : ℝ) : ℝ :=
  1 + (P.alpha - P.beta) * x + bA P * y - (bA P + P.alpha) * (y * y ^ lam P) -
    (1 - y ^ lam P) * bB P x
noncomputable def bSt (P : Params) (z : ℝ) : ℝ :=
  1 - P.beta * z + (bA P * (z * (z ^ lam P)⁻¹) - (2 * bA P + P.alpha) * z +
    (bA P + P.alpha) * (z * z ^ lam P)) / lam P

section
variable (P : Params)

lemma bA_pos : 0 < bA P := by
  have := bl2_lam_pos P; have := P.tau_pos; have := P.tau_lt_one
  unfold bA; apply div_pos <;> nlinarith
lemma bH_pos : 0 < bH P := by
  have := P.eta_pos; have := P.r_pos; have := P.beta_lt_alpha; have := P.alpha_lt_one
  unfold bH; apply div_pos <;> nlinarith
lemma bK_nonneg : 0 ≤ bK P := by
  have := P.omega_le_one; have := P.beta_lt_alpha
  unfold bK; apply mul_nonneg <;> linarith
lemma bK_le : bK P ≤ P.alpha - P.beta := by
  have := P.omega_nonneg; have := P.beta_lt_alpha
  unfold bK; nlinarith
lemma bM_nonneg : 0 ≤ bM P := by
  have := bK_nonneg P; have := P.beta_nonneg; unfold bM; linarith
lemma bM_le : bM P ≤ P.alpha := by
  have := bK_le P; unfold bM; linarith

lemma statePrice_eq : statePrice P = bAA P / ((1 + lam P) * (bAA P + bM P)) := by
  have hl := bl2_lam_pos P; have hr := P.r_pos; have := P.tau_lt_one; have := P.tau_pos
  have := P.eta_pos; have := P.beta_lt_alpha; have := P.alpha_lt_one
  have hm := bM_nonneg P
  set N := P.eta * (1 - P.tau) * lam P * (1 - P.beta) + P.r * P.tau * (1 + lam P) with hN
  set c := P.r * (1 - P.tau) * lam P with hc
  have hcpos : 0 < c := by
    rw [hc]; have : 0 < 1 - P.tau := by linarith
    positivity
  have hNpos : 0 < N := by
    rw [hN]; have : 0 < 1 - P.beta := by linarith
    have : 0 < 1 - P.tau := by linarith
    positivity
  have e1 : bAA P = N / c := by
    have h1t : 1 - P.tau ≠ 0 := by linarith
    unfold bAA bA bH; rw [hN, hc]; field_simp; ring
  have e2 : bM P = (1 - P.omega) * P.alpha + P.omega * P.beta := by
    unfold bM bK; ring
  have hm' : 0 ≤ (1 - P.omega) * P.alpha + P.omega * P.beta := e2 ▸ hm
  unfold statePrice
  rw [e1, e2, ← hN, ← hc]
  field_simp

lemma pi_rel : statePrice P * (1 + lam P) * (bAA P + bM P) = bAA P := by
  have hl := bl2_lam_pos P
  have hAA : 0 < bAA P := by unfold bAA; linarith [bA_pos P, bH_pos P]
  have := bM_nonneg P
  rw [statePrice_eq]; field_simp

lemma pi_pos : 0 < statePrice P := by
  have hl := bl2_lam_pos P
  have hAA : 0 < bAA P := by unfold bAA; linarith [bA_pos P, bH_pos P]
  have := bM_nonneg P
  rw [statePrice_eq]; positivity

lemma pi_le : statePrice P * (1 + lam P) ≤ 1 := by
  have hAA : 0 < bAA P := by unfold bAA; linarith [bA_pos P, bH_pos P]
  have := bM_nonneg P; have := pi_rel P; have := pi_pos P; have := bl2_lam_pos P
  nlinarith

lemma pi_lt_one : statePrice P < 1 := by
  have := pi_le P; have := pi_pos P; have := bl2_lam_pos P; nlinarith

lemma pi_ge : bA P ≤ statePrice P * (1 + lam P) * (bA P + P.alpha) := by
  have := pi_rel P; have := pi_pos P; have := bl2_lam_pos P
  have := bM_le P; have := bH_pos P; have := bA_pos P; have := bM_nonneg P
  unfold bAA at *
  nlinarith [mul_pos (pi_pos P) (by linarith : (0:ℝ) < 1 + lam P)]

lemma reg_form (hreg : Regularity P) :
    bK P * statePrice P * (1 + lam P) < bH P * (1 - statePrice P) := by
  have hl := bl2_lam_pos P; have hr := P.r_pos; have hπ := pi_pos P; have hπ1 := pi_lt_one P
  have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
  unfold Regularity assessRateStar at hreg
  unfold bK bH
  have h1 : 0 < 1 - statePrice P := by linarith
  rw [lt_div_iff₀ (by linarith)] at hreg
  have e : (1 - P.omega) * ((P.alpha - P.beta) / (1 - P.beta)) *
      (P.r * statePrice P / (1 - statePrice P)) * (1 + lam P) =
      ((1 - P.omega) * (P.alpha - P.beta) * statePrice P * (1 + lam P)) * P.r /
        ((1 - P.beta) * (1 - statePrice P)) := by field_simp
  rw [e, div_lt_iff₀ (by positivity)] at hreg
  rw [div_mul_eq_mul_div, lt_div_iff₀ hr]
  nlinarith

lemma ys_pos : 0 < bys P := Real.rpow_pos_of_pos (pi_pos P) _
lemma ys_pow : bys P ^ lam P = statePrice P := by
  unfold bys; rw [one_div, Real.rpow_inv_rpow (pi_pos P).le (bl2_lam_pos P).ne']
lemma ys_lt_one : bys P < 1 :=
  Real.rpow_lt_one (pi_pos P).le (pi_lt_one P) (by have := bl2_lam_pos P; positivity)

lemma fs_eq : bfs P = 1 + bys P * bAA P * lam P / (1 + lam P) := by
  have := pi_rel P; have hl := bl2_lam_pos P
  have e : (bAA P + bM P) * statePrice P = bAA P / (1 + lam P) := by
    rw [eq_div_iff (by linarith)]; linarith
  unfold bfs; rw [e]; field_simp; ring

lemma fs_gt : 1 < bfs P := by
  rw [fs_eq]; have := ys_pos P; have hl := bl2_lam_pos P
  have : 0 < bAA P := by unfold bAA; linarith [bA_pos P, bH_pos P]
  have : 0 < bys P * bAA P * lam P / (1 + lam P) := by positivity
  linarith

lemma f_diag (y : ℝ) (hp : y ^ lam P < 1) :
    bHf P y y = 1 + y * (bAA P - (bAA P + bM P) * y ^ lam P) := by
  have h1 : 1 - y ^ lam P ≠ 0 := by linarith
  unfold bHf bB bAA bM
  field_simp
  ring

lemma f_le_aux (y : ℝ) (hy : 0 ≤ y) :
    1 + y * (bAA P - (bAA P + bM P) * y ^ lam P) ≤ bfs P ∧
    (y ≠ bys P → 1 + y * (bAA P - (bAA P + bM P) * y ^ lam P) < bfs P) := by
  have hl := bl2_lam_pos P
  have hys := ys_pos P
  have hAA : 0 < bAA P := by unfold bAA; linarith [bA_pos P, bH_pos P]
  have hrel := pi_rel P
  have e : (bAA P + bM P) * statePrice P = bAA P / (1 + lam P) := by
    rw [eq_div_iff (by linarith)]; linarith
  set ρ := y / bys P with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hy hys.le
  have hyρ : y = ρ * bys P := by rw [hρ]; field_simp
  have hyp : y ^ lam P = ρ ^ lam P * statePrice P := by
    rw [hyρ, Real.mul_rpow hρ0 hys.le, ys_pow]
  have key : bfs P - (1 + y * (bAA P - (bAA P + bM P) * y ^ lam P)) =
      bys P * bAA P / (1 + lam P) * (ρ * ρ ^ lam P - (1 + lam P) * ρ + lam P) := by
    rw [fs_eq, hyp, hyρ]
    have : (bAA P + bM P) * (ρ ^ lam P * statePrice P) = ρ ^ lam P * (bAA P / (1 + lam P)) := by
      rw [← e]; ring
    rw [this]; field_simp; ring
  have hc : 0 < bys P * bAA P / (1 + lam P) := by positivity
  have hpow : ρ * ρ ^ lam P = (1 + (ρ - 1)) ^ (1 + lam P) := by
    rw [show 1 + (ρ - 1) = ρ by ring]
    rcases hρ0.lt_or_eq with h | h
    · rw [Real.rpow_add h, Real.rpow_one]
    · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
  constructor
  · have hb := one_add_mul_self_le_rpow_one_add (by linarith : (-1:ℝ) ≤ ρ - 1)
      (by linarith : (1:ℝ) ≤ 1 + lam P)
    have : 0 ≤ ρ * ρ ^ lam P - (1 + lam P) * ρ + lam P := by rw [hpow]; nlinarith
    nlinarith [mul_nonneg hc.le this]
  · intro hne
    have hρ1 : ρ - 1 ≠ 0 := by
      intro h; apply hne; rw [hyρ]; have : ρ = 1 := by linarith
      rw [this, one_mul]
    have hb := one_add_mul_self_lt_rpow_one_add (by linarith : (-1:ℝ) ≤ ρ - 1) hρ1
      (by linarith : (1:ℝ) < 1 + lam P)
    have : 0 < ρ * ρ ^ lam P - (1 + lam P) * ρ + lam P := by rw [hpow]; nlinarith
    nlinarith [mul_pos hc this]

lemma gam_pos (hreg : Regularity P) (q p : ℝ) (hq0 : 0 ≤ q) (hqp : q ≤ p)
    (hp : p ≤ statePrice P) :
    0 < (P.alpha - P.beta) * p + bH P * (1 - p) -
      bK P * ((1 - p) * (q * (1 + lam P - q) / (1 - q) ^ 2)) := by
  have hl := bl2_lam_pos P; have hπ1 := pi_lt_one P; have hπle := pi_le P
  have hreg' := reg_form P hreg
  have hk := bK_nonneg P; have hkl := bK_le P; have hh := bH_pos P
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have s1 : (1 - p) * (q * (1 + lam P - q) / (1 - q) ^ 2) ≤ p + lam P * p / (1 - p) := by
    have e : (1 - p) * (q * (1 + lam P - q) / (1 - q) ^ 2) =
        (1 - p) / (1 - q) * (q + lam P * q / (1 - q)) := by field_simp; ring
    rw [e]
    have a1 : (1 - p) / (1 - q) ≤ 1 := by rw [div_le_one h1q]; linarith
    have a2 : q + lam P * q / (1 - q) ≤ p + lam P * p / (1 - p) := by
      have : q / (1 - q) ≤ p / (1 - p) := by
        rw [div_le_div_iff₀ h1q h1p]; nlinarith
      have := mul_le_mul_of_nonneg_left this hl.le
      rw [mul_div_assoc, mul_div_assoc]; linarith
    have a3 : 0 ≤ q + lam P * q / (1 - q) := by positivity
    have a4 : 0 ≤ (1 - p) / (1 - q) := by positivity
    nlinarith
  have s2 : bK P * (1 + lam P) * p < bH P * (1 - p) := by
    have hπ := pi_pos P
    by_cases hp0 : p ≤ 0
    · have : p = 0 := le_antisymm hp0 (le_trans hq0 hqp)
      subst this; simp; exact hh
    push Not at hp0
    have : p * (1 - statePrice P) ≤ statePrice P * (1 - p) := by nlinarith
    have hA : bK P * (1 + lam P) * p * (1 - statePrice P) <
        bH P * (1 - p) * (1 - statePrice P) := by
      calc bK P * (1 + lam P) * p * (1 - statePrice P)
          = bK P * (1 + lam P) * (p * (1 - statePrice P)) := by ring
        _ ≤ bK P * (1 + lam P) * (statePrice P * (1 - p)) := by
          apply mul_le_mul_of_nonneg_left this; positivity
        _ = bK P * statePrice P * (1 + lam P) * (1 - p) := by ring
        _ < bH P * (1 - statePrice P) * (1 - p) := by
          apply mul_lt_mul_of_pos_right hreg' h1p
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right hA (by linarith)
  have s3 : bK P * (lam P * p / (1 - p)) < bH P * (1 - p) := by
    rw [← mul_div_assoc, div_lt_iff₀ h1p]
    have : p * (1 + lam P) ≤ 1 := by nlinarith
    have t1 := mul_lt_mul_of_pos_left s2 hl
    have t2 : bH P * (1 - p) * lam P ≤ bH P * (1 - p) * (1 - p) * (1 + lam P) := by
      have : lam P ≤ (1 - p) * (1 + lam P) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ bH P * (1 - p))
      linarith
    have : bK P * (lam P * p) * (1 + lam P) < bH P * (1 - p) * (1 - p) * (1 + lam P) := by
      nlinarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left s1 hk]

lemma sder (t : ℝ) (ht : 0 < t) (hq : t ^ lam P < 1) :
    HasDerivAt (fun t => t * t ^ lam P / (1 - t ^ lam P))
      (t ^ lam P * (1 + lam P - t ^ lam P) / (1 - t ^ lam P) ^ 2) t := by
  have h1 := Real.hasDerivAt_rpow_const (p := lam P) (Or.inl ht.ne')
  have h2 := ((hasDerivAt_id' t).mul h1).div ((hasDerivAt_const t (1:ℝ)).sub h1)
    (by linarith : (1:ℝ) - t ^ lam P ≠ 0)
  refine h2.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [Real.rpow_sub_one ht.ne']
  have : (1:ℝ) - t ^ lam P ≠ 0 := by linarith
  field_simp
  ring

lemma regionI (hreg : Regularity P) (x y : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ bys P) : bHf P x y ≤ bHf P y y ∧ (x < y → bHf P x y < bHf P y y) := by
  rcases hxy.lt_or_eq with hlt | heq
  swap
  · subst heq; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
  suffices h : bHf P x y < bHf P y y from ⟨h.le, fun _ => h⟩
  have hl := bl2_lam_pos P
  have hy0 : 0 < y := lt_of_le_of_lt hx0 hlt
  have hyp : y ^ lam P ≤ statePrice P := by
    rw [← ys_pow P]; exact Real.rpow_le_rpow hy0.le hy hl.le
  have hπ1 := pi_lt_one P
  have hq : ∀ t ∈ Set.Icc 0 y, t ^ lam P ≤ y ^ lam P := fun t ht =>
    Real.rpow_le_rpow ht.1 ht.2 hl.le
  have hmono : StrictMonoOn (fun t => bHf P t y) (Set.Icc 0 y) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 y)
      (f' := fun t => (P.alpha - P.beta) - (1 - y ^ lam P) * ((P.alpha - P.beta - bH P) +
        bK P * (t ^ lam P * (1 + lam P - t ^ lam P) / (1 - t ^ lam P) ^ 2)))
    · have hc : ContinuousOn (fun t : ℝ => t ^ lam P) (Set.Icc 0 y) :=
        (Real.continuous_rpow_const hl.le).continuousOn
      have hd : ∀ t ∈ Set.Icc 0 y, (1:ℝ) - t ^ lam P ≠ 0 := by
        intro t ht; have := hq t ht; linarith
      unfold bHf bB
      exact ((((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
        continuousOn_const).sub continuousOn_const).sub (continuousOn_const.mul
        ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul
        ((continuousOn_id.mul hc).div (continuousOn_const.sub hc) hd)))))
    · intro t ht
      rw [interior_Icc] at ht
      have hqt : t ^ lam P < 1 := by have := hq t (Set.Ioo_subset_Icc_self ht); linarith
      apply HasDerivAt.hasDerivWithinAt
      unfold bHf bB
      have := sder P t ht.1 hqt
      have := ((((hasDerivAt_id' t).const_mul (P.alpha - P.beta - bH P)).add
        (this.const_mul (bK P))).const_mul (1 - y ^ lam P))
      have h3 := ((((hasDerivAt_id' t).const_mul (P.alpha - P.beta)).const_add 1).add_const
        (bA P * y)).sub_const ((bA P + P.alpha) * (y * y ^ lam P))
      exact (h3.sub this).congr_deriv (by ring)
    · intro t ht
      rw [interior_Icc] at ht
      have hqt := hq t (Set.Ioo_subset_Icc_self ht)
      have := gam_pos P hreg (t ^ lam P) (y ^ lam P)
        (Real.rpow_nonneg ht.1.le _) hqt hyp
      nlinarith
  exact hmono ⟨hx0, hlt.le⟩ ⟨hy0.le, le_rfl⟩ hlt

lemma diag_le (y : ℝ) (hy : 0 ≤ y) (hp : y ^ lam P < 1) :
    bHf P y y ≤ bfs P ∧ (y ≠ bys P → bHf P y y < bfs P) := by
  rw [f_diag P y hp]; exact f_le_aux P y hy

lemma St_ys_lt (hreg : Regularity P) : bSt P (bys P) < bfs P := by
  have hl := bl2_lam_pos P; have hπ := pi_pos P; have hπ1 := pi_lt_one P
  have hy := ys_pos P
  have hrel := pi_rel P
  have hg := gam_pos P hreg (statePrice P) (statePrice P) hπ.le le_rfl le_rfl
  set π := statePrice P with hπdef
  set y := bys P
  have e1 : (bSt P y - 1) * (lam P * π) = y * (-P.beta * lam P * π + bA P - (2 * bA P + P.alpha) * π
      + (bA P + P.alpha) * π ^ 2) := by
    unfold bSt; rw [ys_pow, ← hπdef]; field_simp; ring
  have hdiv : bAA P / (1 + lam P) = π * (bAA P + bM P) := by
    rw [div_eq_iff (by linarith)]; linarith
  have e2 : (bfs P - 1) * (lam P * π) = y * (lam P ^ 2 * π ^ 2 * (bAA P + bM P)) := by
    rw [fs_eq, show bys P * bAA P * lam P / (1 + lam P) = bys P * lam P * (bAA P / (1 + lam P)) by
      ring, hdiv]
    ring
  have e3 : -P.beta * lam P * π + bA P - (2 * bA P + P.alpha) * π + (bA P + P.alpha) * π ^ 2 -
      lam P ^ 2 * π ^ 2 * (bAA P + bM P) =
      -((1 - π) * ((P.alpha - P.beta) * π + bH P * (1 - π)) - bK P * π * (1 + lam P - π)) := by
    unfold bAA bM at *
    linear_combination (π - lam P * π - 1) * hrel
  have e4 : (1 - π) * ((P.alpha - P.beta) * π + bH P * (1 - π)) - bK P * π * (1 + lam P - π) =
      (1 - π) * ((P.alpha - P.beta) * π + bH P * (1 - π) -
        bK P * ((1 - π) * (π * (1 + lam P - π) / (1 - π) ^ 2))) := by
    have : (1 - π) ≠ 0 := by linarith
    field_simp
  have hpos : 0 < (1 - π) * ((P.alpha - P.beta) * π + bH P * (1 - π)) - bK P * π * (1 + lam P - π) := by
    rw [e4]; exact mul_pos (by linarith) hg
  have : (bSt P y - bfs P) * (lam P * π) < 0 := by
    have : (bSt P y - bfs P) * (lam P * π) = y * (-((1 - π) * ((P.alpha - P.beta) * π +
        bH P * (1 - π)) - bK P * π * (1 + lam P - π))) := by
      rw [← e3]; linear_combination e1 - e2
    rw [this]; nlinarith
  have : bSt P y - bfs P < 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hl hπ]
  linarith

lemma Q_nonpos (q : ℝ) (h1 : bA P ≤ q * (1 + lam P) * (bA P + P.alpha))
    (h2 : q * (bA P + P.alpha) ≤ bA P) :
    bA P * (1 - lam P) - (2 * bA P + P.alpha) * q + (bA P + P.alpha) * (1 + lam P) * q ^ 2 ≤ 0 := by
  have ha := bA_pos P; have hl := bl2_lam_pos P; have hα := P.alpha_pos
  have hapos : 0 < bA P + P.alpha := by linarith
  set u := q * (bA P + P.alpha) with hu
  have e : (bA P * (1 - lam P) - (2 * bA P + P.alpha) * q + (bA P + P.alpha) * (1 + lam P) * q ^ 2)
      * (bA P + P.alpha) = bA P * (bA P + P.alpha) * (1 - lam P) - (2 * bA P + P.alpha) * u +
        (1 + lam P) * u ^ 2 := by rw [hu]; ring
  have : (bA P * (1 - lam P) - (2 * bA P + P.alpha) * q + (bA P + P.alpha) * (1 + lam P) * q ^ 2)
      * (bA P + P.alpha) ≤ 0 := by
    rw [e]
    have h1' : bA P ≤ u * (1 + lam P) := by rw [hu]; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2), mul_nonneg hα.le (sub_nonneg.2 h1'),
      mul_nonneg (mul_nonneg hl.le hapos.le) (sub_nonneg.2 h2)]
  by_contra hc; push Not at hc; nlinarith

lemma St_der (z : ℝ) (hz : 0 < z) :
    HasDerivAt (bSt P) (-P.beta + (bA P * (1 - lam P) / z ^ lam P - (2 * bA P + P.alpha) +
      (bA P + P.alpha) * (1 + lam P) * z ^ lam P) / lam P) z := by
  have hl := bl2_lam_pos P
  have hq : 0 < z ^ lam P := Real.rpow_pos_of_pos hz _
  have h1 := Real.hasDerivAt_rpow_const (p := lam P) (Or.inl hz.ne')
  have hA := (hasDerivAt_id' z).mul (h1.inv hq.ne')
  have hB := (hasDerivAt_id' z).mul h1
  have := ((((hA.const_mul (bA P)).sub ((hasDerivAt_id' z).const_mul (2 * bA P + P.alpha))).add
    (hB.const_mul (bA P + P.alpha))).div_const (lam P))
  have h := (((hasDerivAt_id' z).const_mul P.beta).const_sub 1).add this
  unfold bSt
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply]
  rw [Real.rpow_sub_one hz.ne']
  field_simp
  ring

lemma St_lt (hreg : Regularity P) (z : ℝ) (hz : bys P < z) (hz1 : z < 1) :
    bSt P z < bfs P := by
  have hl := bl2_lam_pos P; have ha := bA_pos P; have hα := P.alpha_pos
  have hy := ys_pos P
  have hz0 : 0 < z := by linarith
  have hq : 0 < z ^ lam P := Real.rpow_pos_of_pos hz0 _
  have hq1 : z ^ lam P < 1 := Real.rpow_lt_one hz0.le hz1 hl
  have hfs := fs_gt P
  by_cases hc : z ^ lam P * (bA P + P.alpha) ≤ bA P
  · set z0 := (bA P / (bA P + P.alpha)) ^ (1 / lam P) with hz0def
    have hzz0 : z ≤ z0 := by
      have : z ^ lam P ≤ bA P / (bA P + P.alpha) := by
        rw [le_div_iff₀ (by linarith)]; exact hc
      have := Real.rpow_le_rpow hq.le this (by positivity : 0 ≤ 1 / lam P)
      rwa [← Real.rpow_mul hz0.le, mul_one_div_cancel hl.ne', Real.rpow_one] at this
    have hanti : AntitoneOn (bSt P) (Set.Icc (bys P) z0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := fun z => -P.beta + (bA P * (1 - lam P) / z ^ lam P - (2 * bA P + P.alpha) +
          (bA P + P.alpha) * (1 + lam P) * z ^ lam P) / lam P)
      · intro t ht
        exact (St_der P t (lt_of_lt_of_le hy ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (St_der P t (hy.trans ht.1)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := hy.trans ht.1
        have htq : 0 < t ^ lam P := Real.rpow_pos_of_pos ht0 _
        have hπt : statePrice P ≤ t ^ lam P := by
          rw [← ys_pow P]; exact Real.rpow_le_rpow hy.le ht.1.le hl.le
        have ht2 : t ^ lam P * (bA P + P.alpha) ≤ bA P := by
          have : t ^ lam P ≤ z0 ^ lam P := Real.rpow_le_rpow ht0.le ht.2.le hl.le
          rw [hz0def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hl.ne',
            Real.rpow_one, le_div_iff₀ (by linarith)] at this
          exact this
        have hQ := Q_nonpos P (t ^ lam P) (by
          have := pi_ge P
          nlinarith [mul_le_mul_of_nonneg_right hπt
            (by positivity : (0:ℝ) ≤ (1 + lam P) * (bA P + P.alpha))]) ht2
        have : bA P * (1 - lam P) / t ^ lam P - (2 * bA P + P.alpha) +
            (bA P + P.alpha) * (1 + lam P) * t ^ lam P ≤ 0 := by
          have e : bA P * (1 - lam P) / t ^ lam P - (2 * bA P + P.alpha) +
            (bA P + P.alpha) * (1 + lam P) * t ^ lam P =
            (bA P * (1 - lam P) - (2 * bA P + P.alpha) * t ^ lam P +
              (bA P + P.alpha) * (1 + lam P) * (t ^ lam P) ^ 2) / t ^ lam P := by
            field_simp
          rw [e]; exact div_nonpos_of_nonpos_of_nonneg hQ htq.le
        have : 0 ≤ P.beta := P.beta_nonneg
        have : (bA P * (1 - lam P) / t ^ lam P - (2 * bA P + P.alpha) +
            (bA P + P.alpha) * (1 + lam P) * t ^ lam P) / lam P ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by assumption) hl.le
        linarith
    have := hanti ⟨le_rfl, hz.le.trans hzz0⟩ ⟨hz.le, hzz0⟩ hz.le
    linarith [St_ys_lt P hreg]
  · push Not at hc
    have : bSt P z - 1 = -P.beta * z + z * ((1 - z ^ lam P) * (bA P - (bA P + P.alpha) * z ^ lam P)
        / z ^ lam P) / lam P := by
      unfold bSt; field_simp; ring
    have h1 : (1 - z ^ lam P) * (bA P - (bA P + P.alpha) * z ^ lam P) / z ^ lam P < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hq
    have h2 : z * ((1 - z ^ lam P) * (bA P - (bA P + P.alpha) * z ^ lam P) / z ^ lam P) / lam P < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz0 h1) hl
    have : 0 ≤ P.beta := P.beta_nonneg
    nlinarith

lemma Hy_der (x t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => bHf P x t) (bA P - (bA P + P.alpha) * (t ^ lam P + t * (lam P * t ^ (lam P - 1)))
      + lam P * t ^ (lam P - 1) * bB P x) t := by
  have h1 := Real.hasDerivAt_rpow_const (p := lam P) (Or.inl ht.ne')
  have hB := (hasDerivAt_id' t).mul h1
  have h := (((((hasDerivAt_id' t).const_mul (bA P)).const_add (1 + (P.alpha - P.beta) * x)).sub
    (hB.const_mul (bA P + P.alpha))).sub (((hasDerivAt_const t (1:ℝ)).sub h1).mul_const (bB P x)))
  unfold bHf
  refine h.congr_deriv ?_
  ring

lemma crit_ident (x t : ℝ) (ht : 0 < t)
    (hd : bA P - (bA P + P.alpha) * (t ^ lam P + t * (lam P * t ^ (lam P - 1)))
      + lam P * t ^ (lam P - 1) * bB P x = 0) :
    bHf P x t = bSt P t - (P.alpha - P.beta) * (t - x) := by
  have hl := bl2_lam_pos P
  have hq : 0 < t ^ lam P := Real.rpow_pos_of_pos ht _
  rw [Real.rpow_sub_one ht.ne'] at hd
  have hB : bB P x = t * ((bA P + P.alpha) * (1 + lam P) * t ^ lam P - bA P) / (lam P * t ^ lam P) := by
    field_simp at hd ⊢
    linarith
  unfold bHf bSt
  rw [hB]
  field_simp
  ring

lemma at_max (hreg : Regularity P) (x t : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (ht : t ∈ Set.Icc x 1) (hmax : IsMaxOn (fun t => bHf P x t) (Set.Icc x 1) t) :
    bHf P x t ≤ bfs P ∧ (bfs P ≤ bHf P x t → x = bys P ∧ t = bys P) := by
  have hl := bl2_lam_pos P
  have hys1 := ys_lt_one P
  have hfs := fs_gt P
  by_cases hty : t ≤ bys P
  · have hI := regionI P hreg x t hx0 ht.1 hty
    have hq : t ^ lam P < 1 :=
      Real.rpow_lt_one (hx0.trans ht.1) (lt_of_le_of_lt hty hys1) hl
    have hD := diag_le P t (hx0.trans ht.1) hq
    refine ⟨hI.1.trans hD.1, fun hge => ?_⟩
    have hxt : x = t := by
      by_contra hne
      have := hI.2 (lt_of_le_of_ne ht.1 hne); linarith [hD.1]
    have htys : t = bys P := by
      by_contra hne
      have := hD.2 hne; linarith [hI.1]
    exact ⟨hxt.trans htys, htys⟩
  push Not at hty
  suffices h : bHf P x t < bfs P from ⟨h.le, fun h' => absurd h' (not_le.2 h)⟩
  rcases ht.1.lt_or_eq with hxt | hxt
  swap
  · subst hxt
    have hq : x ^ lam P < 1 := Real.rpow_lt_one hx0 hx1 hl
    exact (diag_le P x hx0 hq).2 (ne_of_gt hty)
  rcases ht.2.lt_or_eq with ht1 | ht1
  swap
  · subst ht1
    unfold bHf; rw [Real.one_rpow]
    have := P.beta_lt_alpha; have := P.beta_nonneg
    have := mul_lt_mul_of_pos_left hx1 (by linarith : 0 < P.alpha - P.beta)
    nlinarith
  have ht0 : 0 < t := (ys_pos P).trans hty
  have hloc : IsLocalMax (fun t => bHf P x t) t :=
    hmax.isLocalMax (Icc_mem_nhds hxt ht1)
  have hd := hloc.hasDerivAt_eq_zero (Hy_der P x t ht0)
  rw [crit_ident P x t ht0 hd]
  have := St_lt P hreg t hty ht1
  have := P.beta_lt_alpha
  nlinarith

lemma H_le (hreg : Regularity P) (x y : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hx1 : x < 1) : bHf P x y ≤ bfs P ∧ (bfs P ≤ bHf P x y → x = bys P ∧ y = bys P) := by
  have hl := bl2_lam_pos P
  have hcont : ContinuousOn (fun t => bHf P x t) (Set.Icc x 1) := by
    have hc : ContinuousOn (fun t : ℝ => t ^ lam P) (Set.Icc x 1) :=
      (Real.continuous_rpow_const hl.le).continuousOn
    unfold bHf
    exact ((((continuousOn_const.add continuousOn_const).add
      (continuousOn_const.mul continuousOn_id)).sub (continuousOn_const.mul
      (continuousOn_id.mul hc))).sub ((continuousOn_const.sub hc).mul continuousOn_const))
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith)) hcont
  have hyI : y ∈ Set.Icc x 1 := ⟨hxy, hy1⟩
  have h1 := at_max P hreg x t hx0 hx1 ht hmax
  have hle : bHf P x y ≤ bHf P x t := hmax hyI
  refine ⟨hle.trans h1.1, fun hge => ?_⟩
  have hmax' : IsMaxOn (fun t => bHf P x t) (Set.Icc x 1) y := by
    intro s hs
    have := hmax hs
    simp only [Set.mem_ofPred_eq] at this ⊢
    linarith [h1.1]
  exact (at_max P hreg x y hx0 hx1 hyI hmax').2 hge

lemma aVd (V D CB : ℝ) : bA P * defaultBoundary P V D CB =
    P.tau * (premium P V D + depositCost P D + CB) / P.r := by
  have hl := bl2_lam_pos P; have hr := P.r_pos; have := P.tau_lt_one
  have : 1 - P.tau ≠ 0 := by linarith
  unfold bA defaultBoundary defaultBoundaryOf
  field_simp

lemma TV_eq (V D CB : ℝ) (_hV : 0 < V) : totalValue P V D CB = D + V +
    (bA P * defaultBoundary P V D CB - (premium P V D + depositCost P D) / P.r) *
      (1 - statePriceAt P V (liqBoundary P V D CB)) +
    (max ((1 - P.alpha) * liqBoundary P V D CB - D) 0 - liqBoundary P V D CB) *
      statePriceAt P V (liqBoundary P V D CB) := by
  rw [aVd]
  unfold totalValue debtValue equityValue equityGivenBoundary
  have hr := P.r_pos
  field_simp
  ring

lemma ID_eq (V D : ℝ) (hV : 0 < V) :
    (premium P V D + depositCost P D) / P.r =
      V * (bK P * (D / V / (1 - P.beta) * (D / V / (1 - P.beta)) ^ lam P /
        (1 - (D / V / (1 - P.beta)) ^ lam P)) + (1 - P.beta) * (D / V / (1 - P.beta)) -
          bH P * (D / V / (1 - P.beta))) := by
  have hr := P.r_pos
  have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
  have hm : max (P.alpha - P.beta) 0 = P.alpha - P.beta := max_eq_left (by linarith [P.beta_lt_alpha])
  unfold premium assessRate fairRate depositCost bK bH
  rw [hm]
  set q := (D / V / (1 - P.beta)) ^ lam P
  field_simp
  ring

lemma TV_le (hreg : Regularity P) (V D CB : ℝ) (hV : 0 < V) (hF : Feasible P V D CB) :
    totalValue P V D CB ≤ V * bfs P ∧
    (V * bfs P ≤ totalValue P V D CB →
      D / V / (1 - P.beta) = bys P ∧ liqBoundary P V D CB / V = bys P ∧
      regBoundary P D ≤ defaultBoundary P V D CB) := by
  obtain ⟨hD0, hDV, hCB0, hVd⟩ := hF
  have hl := bl2_lam_pos P
  have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
  have ha := bA_pos P
  set x := D / V / (1 - P.beta) with hx
  set L := liqBoundary P V D CB with hL
  set y := L / V with hy
  have hDx : D = (1 - P.beta) * V * x := by rw [hx]; field_simp
  have hVb : regBoundary P D = V * x := by unfold regBoundary; rw [hx]; field_simp
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_div, div_lt_one (by positivity)]; linarith
  have hVbL : regBoundary P D ≤ L := le_max_left _ _
  have hVdL : defaultBoundary P V D CB ≤ L := le_max_right _ _
  have hxy : x ≤ y := by rw [hy, le_div_iff₀ hV]; rw [hVb] at hVbL; linarith
  have hLV : L ≤ V := by
    rw [hL, liqBoundary]; apply max_le _ hVd
    rw [hVb]; nlinarith
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hV]; exact hLV
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hp : statePriceAt P V L = y ^ lam P := rfl
  have hp1 : y ^ lam P ≤ 1 := Real.rpow_le_one hy0 hy1 hl.le
  have hp0 : 0 ≤ y ^ lam P := Real.rpow_nonneg hy0 _
  have hLy : L = V * y := by rw [hy]; field_simp
  have hmax : max ((1 - P.alpha) * L - D) 0 ≤ (1 - P.alpha) * (L - regBoundary P D) := by
    apply max_le
    · rw [hVb, hDx]
      have := P.beta_lt_alpha
      nlinarith [mul_nonneg (mul_nonneg hV.le hx0) (by linarith : (0:ℝ) ≤ P.alpha - P.beta)]
    · have := P.alpha_lt_one; nlinarith
  have key : D + V + (bA P * L - (premium P V D + depositCost P D) / P.r) * (1 - y ^ lam P) +
      ((1 - P.alpha) * (L - regBoundary P D) - L) * y ^ lam P = V * bHf P x y := by
    rw [ID_eq P V D hV, ← hx, hLy, hVb, hDx]
    unfold bHf bB
    ring
  have hTV := TV_eq P V D CB hV
  rw [← hL, hp] at hTV
  have hle : totalValue P V D CB ≤ V * bHf P x y := by
    rw [hTV, ← key]
    have h1 : bA P * defaultBoundary P V D CB ≤ bA P * L := mul_le_mul_of_nonneg_left hVdL ha.le
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - y ^ lam P),
      mul_le_mul_of_nonneg_right hmax hp0]
  have hH := H_le P hreg x y hx0 hxy hy1 hx1
  refine ⟨hle.trans (mul_le_mul_of_nonneg_left hH.1 hV.le), fun hge => ?_⟩
  have hHeq : bfs P ≤ bHf P x y := by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_left hc hV; linarith
  obtain ⟨hxs, hys⟩ := hH.2 hHeq
  refine ⟨hxs, hys, ?_⟩
  by_contra hc; push Not at hc
  have hLb : L = regBoundary P D := max_eq_left hc.le
  have hyx : y = x := by rw [hy, hLb, hVb]; field_simp
  have hp1' : y ^ lam P < 1 := by rw [hyx]; exact Real.rpow_lt_one hx0 hx1 hl
  have hlt : totalValue P V D CB < V * bHf P x y := by
    rw [hTV, ← key]
    have h1 : bA P * defaultBoundary P V D CB < bA P * L := by
      rw [hLb]; exact mul_lt_mul_of_pos_left hc ha
    nlinarith [mul_lt_mul_of_pos_right h1 (by linarith : 0 < 1 - y ^ lam P),
      mul_le_mul_of_nonneg_right hmax hp0]
  have := mul_le_mul_of_nonneg_left hH.1 hV.le
  linarith

noncomputable def bDs (P : Params) (V : ℝ) : ℝ := (1 - P.beta) * bys P * V
noncomputable def bCs (P : Params) (V : ℝ) : ℝ :=
  bys P * V * (P.r * (1 + lam P) / ((1 - P.tau) * lam P)) -
    (premium P V (bDs P V) + depositCost P (bDs P V))

lemma xs_eq (V : ℝ) (hV : 0 < V) : bDs P V / V / (1 - P.beta) = bys P := by
  have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
  unfold bDs; field_simp

lemma rate_s (V : ℝ) (hV : 0 < V) : assessRate P V (bDs P V) = assessRateStar P := by
  have hm : max (P.alpha - P.beta) 0 = P.alpha - P.beta := max_eq_left (by linarith [P.beta_lt_alpha])
  unfold assessRate fairRate assessRateStar
  rw [xs_eq P V hV, ys_pow, hm]
  have := pi_lt_one P
  have : 1 - statePrice P ≠ 0 := by linarith
  field_simp

lemma regB_s (V : ℝ) : regBoundary P (bDs P V) = bys P * V := by
  have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
  unfold regBoundary bDs; field_simp

lemma defB_s (V : ℝ) : defaultBoundary P V (bDs P V) (bCs P V) = bys P * V := by
  have hl := bl2_lam_pos P; have hr := P.r_pos; have := P.tau_lt_one
  have : 1 - P.tau ≠ 0 := by linarith
  unfold defaultBoundary defaultBoundaryOf bCs
  field_simp
  ring

lemma liq_s (V : ℝ) : liqBoundary P V (bDs P V) (bCs P V) = bys P * V := by
  unfold liqBoundary; rw [regB_s, defB_s, max_self]

lemma Cs_pos (hreg : Regularity P) (V : ℝ) (hV : 0 < V) : 0 < bCs P V := by
  have hl := bl2_lam_pos P; have hr := P.r_pos; have := P.tau_lt_one; have := P.tau_pos
  have hy := ys_pos P
  have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
  have hb1 : 1 - P.beta ≤ 1 := by linarith [P.beta_nonneg]
  have hg : assessRate P V (bDs P V) < P.eta := by
    rw [rate_s P V hV]
    have := hreg; unfold Regularity at this
    have : P.eta / (1 + lam P) ≤ P.eta := div_le_self P.eta_pos.le (by linarith)
    linarith
  have e : bCs P V = bys P * V * (P.r * (1 + lam P) / ((1 - P.tau) * lam P) -
      (1 - P.beta) * (assessRate P V (bDs P V) + (P.r - P.eta))) := by
    unfold bCs premium depositCost bDs; ring
  rw [e]
  apply mul_pos (by positivity)
  have h1 : P.r < P.r * (1 + lam P) / ((1 - P.tau) * lam P) := by
    rw [lt_div_iff₀ (by have : 0 < 1 - P.tau := by linarith
                        positivity)]
    have : (1 - P.tau) * lam P < 1 + lam P := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left this hr]
  rcases le_or_gt 0 (assessRate P V (bDs P V) + (P.r - P.eta)) with h0 | h0
  · nlinarith
  · nlinarith

lemma feas_s (hreg : Regularity P) (V : ℝ) (hV : 0 < V) : Feasible P V (bDs P V) (bCs P V) := by
  have hy := ys_pos P; have hy1 := ys_lt_one P
  have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
  refine ⟨by unfold bDs; positivity, ?_, (Cs_pos P hreg V hV).le, ?_⟩
  · unfold bDs; have := mul_lt_mul_of_pos_left hy1 hb; nlinarith
  · rw [defB_s]; nlinarith

lemma TV_s (V : ℝ) (hV : 0 < V) : totalValue P V (bDs P V) (bCs P V) = V * bfs P := by
  have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
  have hπ1 := pi_lt_one P
  rw [TV_eq P V _ _ hV, defB_s, liq_s, ID_eq P V _ hV, xs_eq P V hV]
  have hp : statePriceAt P V (bys P * V) = statePrice P := by
    unfold statePriceAt; rw [show bys P * V / V = bys P by field_simp, ys_pow]
  rw [hp]
  have hmax : max ((1 - P.alpha) * (bys P * V) - bDs P V) 0 = 0 := by
    apply max_eq_right; unfold bDs
    have := P.beta_lt_alpha; have := ys_pos P
    nlinarith [mul_pos (mul_pos (ys_pos P) hV) (by linarith : (0:ℝ) < P.alpha - P.beta)]
  rw [hmax, ys_pow]
  unfold bfs bDs bAA bM
  have : 1 - statePrice P ≠ 0 := by linarith
  field_simp
  ring

lemma strat_iff (hreg : Regularity P) (V : ℝ) (hV : 0 < V) (D CB : ℝ) :
    IsStrategic P V D CB ↔ D = bDs P V ∧ CB = bCs P V := by
  constructor
  · rintro ⟨hF, hmax⟩
    have h1 := hmax _ _ (feas_s P hreg V hV)
    rw [TV_s P V hV] at h1
    obtain ⟨hx, hy, hbd⟩ := (TV_le P hreg V D CB hV hF).2 h1
    have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
    have hD : D = bDs P V := by
      unfold bDs; rw [← hx]; field_simp
    refine ⟨hD, ?_⟩
    have hL : liqBoundary P V D CB = defaultBoundary P V D CB := max_eq_right hbd
    have hVd : defaultBoundary P V D CB = bys P * V := by
      rw [← hL, ← hy]; field_simp
    subst hD
    have := defB_s P V
    rw [← this] at hVd
    have hl := bl2_lam_pos P; have hr := P.r_pos; have := P.tau_lt_one
    have hk : 0 < (1 - P.tau) * (lam P / (1 + lam P)) / P.r := by
      have : 0 < 1 - P.tau := by linarith
      positivity
    unfold defaultBoundary defaultBoundaryOf at hVd
    have : (1 - P.tau) * (lam P / (1 + lam P)) / P.r * CB =
        (1 - P.tau) * (lam P / (1 + lam P)) / P.r * bCs P V := by
      linear_combination hVd
    exact mul_left_cancel₀ hk.ne' this
  · rintro ⟨rfl, rfl⟩
    refine ⟨feas_s P hreg V hV, fun D' CB' hF' => ?_⟩
    rw [TV_s P V hV]
    exact (TV_le P hreg V D' CB' hV hF').1

lemma sp_s (V : ℝ) (hV : 0 < V) : statePriceAt P V (bys P * V) = statePrice P := by
  unfold statePriceAt; rw [show bys P * V / V = bys P by field_simp, ys_pow]

lemma debt_s (V : ℝ) (hV : 0 < V) :
    debtValue P V (bDs P V) (bCs P V) = bCs P V * (1 - statePrice P) / P.r := by
  unfold debtValue
  rw [liq_s, sp_s P V hV]
  have hmax : max ((1 - P.alpha) * (bys P * V) - bDs P V) 0 = 0 := by
    apply max_eq_right; unfold bDs
    have := P.beta_lt_alpha
    nlinarith [mul_pos (mul_pos (ys_pos P) hV) (by linarith : (0:ℝ) < P.alpha - P.beta)]
  rw [hmax]; ring

lemma debt_ratio (V : ℝ) (hV : 0 < V) :
    debtValue P V (bDs P V) (bCs P V) / V = debtRatioStar P := by
  have hl := bl2_lam_pos P; have hr := P.r_pos; have := P.tau_lt_one
  have hπ1 := pi_lt_one P
  have h1t : 1 - P.tau ≠ 0 := by linarith
  have h1p : 1 - statePrice P ≠ 0 := by linarith
  have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
  have hID := ID_eq P V (bDs P V) hV
  rw [xs_eq P V hV, ys_pow] at hID
  have hC : bCs P V / P.r = bys P * V * ((1 + lam P) / ((1 - P.tau) * lam P)) -
      V * (bK P * (bys P * statePrice P / (1 - statePrice P)) + (1 - P.beta) * bys P -
        bH P * bys P) := by
    rw [← hID]; unfold bCs; field_simp
  have e1 : debtValue P V (bDs P V) (bCs P V) / V = bys P * ((1 - statePrice P) *
      ((1 + lam P) / ((1 - P.tau) * lam P) - (1 - P.beta) + bH P) - bK P * statePrice P) := by
    rw [debt_s P V hV, mul_div_right_comm, hC]
    field_simp; ring
  have hrel := pi_rel P
  unfold bAA bM at hrel
  have e2 : (1 - statePrice P) * ((1 + lam P) / ((1 - P.tau) * lam P) - (1 - P.beta) + bH P) -
      bK P * statePrice P - (P.tau / (1 - P.tau) + P.beta + (1 - P.beta) * (P.eta / P.r) *
        (lam P / (1 + lam P)) + (1 - statePrice P) / lam P) =
      -(statePrice P * (1 + lam P) * (bA P + bH P + (P.beta + bK P)) - (bA P + bH P)) /
        (1 + lam P) := by
    unfold bA bH; field_simp; ring
  rw [hrel, sub_self, neg_zero, zero_div, sub_eq_zero] at e2
  rw [e1, e2]; unfold debtRatioStar bys; ring

end

theorem solution (P : Params) (hreg : Regularity P) (V : ℝ) (hV : 0 < V) :
    (∃! z : ℝ × ℝ, IsStrategic P V z.1 z.2) ∧
    ∀ D CB : ℝ, IsStrategic P V D CB →
      statePriceAt P V (regBoundary P D) = statePrice P ∧
      regBoundary P D / V = statePrice P ^ (1 / lam P) ∧
      defaultBoundary P V D CB / V = statePrice P ^ (1 / lam P) ∧
      D / V = depositRatioStar P ∧
      debtValue P V D CB / V = debtRatioStar P ∧
      creditSpread P V D CB = spreadStar P ∧
      assessRate P V D = assessRateStar P := by
  refine ⟨⟨(bDs P V, bCs P V), (strat_iff P hreg V hV _ _).2 ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨D, CB⟩ h
    obtain ⟨h1, h2⟩ := (strat_iff P hreg V hV D CB).1 h
    simp only [h1, h2]
  · intro D CB h
    obtain ⟨rfl, rfl⟩ := (strat_iff P hreg V hV D CB).1 h
    have hb : 0 < 1 - P.beta := by linarith [P.beta_lt_alpha, P.alpha_lt_one]
    have hr := P.r_pos; have hπ1 := pi_lt_one P
    refine ⟨?_, ?_, ?_, ?_, debt_ratio P V hV, ?_, rate_s P V hV⟩
    · rw [regB_s]; exact sp_s P V hV
    · rw [regB_s]; unfold bys; field_simp
    · rw [defB_s]; unfold bys; field_simp
    · unfold bDs depositRatioStar bys; field_simp
    · unfold creditSpread spreadStar
      rw [debt_s P V hV]
      have := Cs_pos P hreg V hV
      have : 1 - statePrice P ≠ 0 := by linarith
      field_simp
      ring
