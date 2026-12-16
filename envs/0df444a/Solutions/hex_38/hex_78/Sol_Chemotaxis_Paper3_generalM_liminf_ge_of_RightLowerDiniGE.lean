-- Prove2me | solution 1 for Chemotaxis.Paper3.generalM_liminf_ge_of_RightLowerDiniGE
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:51.995551+00:00
-- url     : https://prove2.me/submissions/5212c7b3-8322-4c93-9860-d502b8677bc2

import Definitions.hex_dd.hex_d9.Def_Chemotaxis_Paper2_UnitPointLogisticODE
import Definitions.hex_bb.hex_61.Def_Chemotaxis_Paper3_GeneralMScalarDiniExact
import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Definitions.hex_e5.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceLogistic
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2
open Filter Set
open scoped Topology
@[simp] lemma bernoulliLogisticDenominator_zero
    (p : CM2Params) (u₀ : ℝ) :
    bernoulliLogisticDenominator p u₀ 0 = u₀ ^ (-p.α) := by
  simp [bernoulliLogisticDenominator, bernoulliLogisticWeight]
@[simp] lemma bernoulliLogisticSolution_of_nonneg
    (p : CM2Params) (u₀ t : ℝ) (ht : 0 ≤ t) :
    bernoulliLogisticSolution p u₀ t = bernoulliLogisticForward p u₀ t := by
  simp [bernoulliLogisticSolution, ht]
@[simp] lemma bernoulliLogisticSolution_of_neg
    (p : CM2Params) (u₀ t : ℝ) (ht : t < 0) :
    bernoulliLogisticSolution p u₀ t =
      u₀ * Real.exp ((p.a - p.b * u₀ ^ p.α) * t) := by
  simp [bernoulliLogisticSolution, not_le.mpr ht]
lemma bernoulliLogisticDenominator_pos_of_nonneg_time
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    0 < bernoulliLogisticDenominator p u₀ t := by
  set w := bernoulliLogisticWeight p t
  have hw_pos : 0 < w := by
    simpa [w, bernoulliLogisticWeight, mul_assoc] using
      (Real.exp_pos (-(p.α * p.a) * t))
  have harg_nonpos : -(p.α * p.a) * t ≤ 0 := by
    have hprod : 0 ≤ (p.α * p.a) * t :=
      mul_nonneg (mul_nonneg p.hα.le ha.le) ht
    linarith
  have hw_le_one : w ≤ 1 := by
    simpa [w, bernoulliLogisticWeight] using Real.exp_le_one_iff.mpr harg_nonpos
  have hc_pos : 0 < u₀ ^ (-p.α) := Real.rpow_pos_of_pos hu₀ _
  have hq_pos : 0 < p.b / p.a := div_pos hb ha
  have hden_eq :
      bernoulliLogisticDenominator p u₀ t =
        u₀ ^ (-p.α) * w + (p.b / p.a) * (1 - w) := by
    simp [bernoulliLogisticDenominator, w]
    ring
  rw [hden_eq]
  exact add_pos_of_pos_of_nonneg (mul_pos hc_pos hw_pos)
    (mul_nonneg hq_pos.le (sub_nonneg.mpr hw_le_one))
lemma bernoulliLogisticSolution_pos
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) :
    0 < bernoulliLogisticSolution p u₀ t := by
  by_cases ht : 0 ≤ t
  · rw [bernoulliLogisticSolution_of_nonneg p u₀ t ht]
    exact Real.rpow_pos_of_pos
      (bernoulliLogisticDenominator_pos_of_nonneg_time p ha hb hu₀ ht) _
  · have ht_neg : t < 0 := not_le.mp ht
    rw [bernoulliLogisticSolution_of_neg p u₀ t ht_neg]
    exact mul_pos hu₀ (Real.exp_pos _)
lemma bernoulliLogisticWeight_hasDerivAt (p : CM2Params) (t : ℝ) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticWeight p s)
      (-(p.α * p.a) * bernoulliLogisticWeight p t) t := by
  have h :=
    (((hasDerivAt_id t).const_mul (-(p.α * p.a))).exp)
  simpa [bernoulliLogisticWeight, mul_comm, mul_left_comm, mul_assoc] using h
lemma bernoulliLogisticDenominator_hasDerivAt
    (p : CM2Params) (u₀ t : ℝ) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticDenominator p u₀ s)
      ((u₀ ^ (-p.α) - p.b / p.a) *
        (-(p.α * p.a) * bernoulliLogisticWeight p t)) t := by
  have hweight := bernoulliLogisticWeight_hasDerivAt p t
  have hmul :=
    hweight.const_mul (u₀ ^ (-p.α) - p.b / p.a)
  simpa [bernoulliLogisticDenominator, mul_comm, mul_left_comm, mul_assoc] using
    hmul.const_add (p.b / p.a)
lemma bernoulliLogisticForward_hasDerivAt_raw
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticForward p u₀ s)
      (((u₀ ^ (-p.α) - p.b / p.a) *
          (-(p.α * p.a) * bernoulliLogisticWeight p t)) *
        (-1 / p.α) *
        (bernoulliLogisticDenominator p u₀ t) ^ (-1 / p.α - 1)) t := by
  have hden_pos :
      0 < bernoulliLogisticDenominator p u₀ t :=
    bernoulliLogisticDenominator_pos_of_nonneg_time p ha hb hu₀ ht
  have hden_ne : bernoulliLogisticDenominator p u₀ t ≠ 0 :=
    ne_of_gt hden_pos
  have hden := bernoulliLogisticDenominator_hasDerivAt p u₀ t
  simpa [bernoulliLogisticForward] using
    (hden.rpow_const (Or.inl hden_ne) (p := -1 / p.α))
lemma bernoulliLogisticForward_raw_derivative_eq_vectorField
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    (((u₀ ^ (-p.α) - p.b / p.a) *
          (-(p.α * p.a) * bernoulliLogisticWeight p t)) *
        (-1 / p.α) *
        (bernoulliLogisticDenominator p u₀ t) ^ (-1 / p.α - 1)) =
      bernoulliLogisticForward p u₀ t *
        (p.a - p.b * (bernoulliLogisticForward p u₀ t) ^ p.α) := by
  set D := bernoulliLogisticDenominator p u₀ t
  have hD_pos : 0 < D := by
    simpa [D] using
      bernoulliLogisticDenominator_pos_of_nonneg_time p ha hb hu₀ ht
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  have ha_ne : p.a ≠ 0 := ne_of_gt ha
  have hD_sub :
      D - p.b / p.a =
        (u₀ ^ (-p.α) - p.b / p.a) * bernoulliLogisticWeight p t := by
    simp [D, bernoulliLogisticDenominator]
  have hfactor :
      (u₀ ^ (-p.α) - p.b / p.a) *
          (-(p.α * p.a) * bernoulliLogisticWeight p t) =
        -(p.α * p.a) * (D - p.b / p.a) := by
    rw [hD_sub]
    ring
  have hpow_add :
      D ^ (-1 / p.α - 1) = D ^ (-1 / p.α) * D⁻¹ := by
    rw [show -1 / p.α - 1 = -1 / p.α + (-1 : ℝ) by ring]
    rw [Real.rpow_add hD_pos]
    rw [Real.rpow_neg_one]
  have hpow_alpha :
      (D ^ (-1 / p.α)) ^ p.α = D⁻¹ := by
    rw [← Real.rpow_mul hD_pos.le]
    have hmul : (-1 / p.α) * p.α = -1 := by
      field_simp [hα_ne]
    rw [hmul, Real.rpow_neg_one]
  calc
    (((u₀ ^ (-p.α) - p.b / p.a) *
          (-(p.α * p.a) * bernoulliLogisticWeight p t)) *
        (-1 / p.α) * D ^ (-1 / p.α - 1))
        = (-(p.α * p.a) * (D - p.b / p.a)) *
            (-1 / p.α) * D ^ (-1 / p.α - 1) := by rw [hfactor]
    _ = p.a * (D - p.b / p.a) * (D ^ (-1 / p.α) * D⁻¹) := by
      rw [hpow_add]
      field_simp [hα_ne]
    _ = D ^ (-1 / p.α) * (p.a - p.b * D⁻¹) := by
      field_simp [hD_ne, ha_ne]
    _ = bernoulliLogisticForward p u₀ t *
        (p.a - p.b * (bernoulliLogisticForward p u₀ t) ^ p.α) := by
      rw [show bernoulliLogisticForward p u₀ t = D ^ (-1 / p.α) by
        simp [bernoulliLogisticForward, D]]
      rw [hpow_alpha]
lemma bernoulliLogisticForward_hasDerivAt
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticForward p u₀ s)
      (bernoulliLogisticForward p u₀ t *
        (p.a - p.b * (bernoulliLogisticForward p u₀ t) ^ p.α)) t :=
  (bernoulliLogisticForward_hasDerivAt_raw p ha hb hu₀ ht).congr_deriv
    (bernoulliLogisticForward_raw_derivative_eq_vectorField p ha hb hu₀ ht)
@[simp] lemma bernoulliLogisticForward_zero
    (p : CM2Params) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    bernoulliLogisticForward p u₀ 0 = u₀ := by
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  rw [bernoulliLogisticForward, bernoulliLogisticDenominator_zero]
  rw [← Real.rpow_mul hu₀.le]
  have hmul : (-p.α) * (-1 / p.α) = 1 := by
    field_simp [hα_ne]
  rw [hmul, Real.rpow_one]
lemma bernoulliLogisticSolution_hasDerivAt_of_pos_time
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s)
      (bernoulliLogisticSolution p u₀ t *
        (p.a - p.b * (bernoulliLogisticSolution p u₀ t) ^ p.α)) t := by
  have hbranch :
      (fun s : ℝ => bernoulliLogisticSolution p u₀ s) =ᶠ[𝓝 t]
        (fun s : ℝ => bernoulliLogisticForward p u₀ s) := by
    filter_upwards [eventually_ge_nhds ht] with s hs
    exact bernoulliLogisticSolution_of_nonneg p u₀ s hs
  have hsol_t :
      bernoulliLogisticSolution p u₀ t =
        bernoulliLogisticForward p u₀ t :=
    bernoulliLogisticSolution_of_nonneg p u₀ t ht.le
  simpa [hsol_t] using
    (bernoulliLogisticForward_hasDerivAt p ha hb hu₀ ht.le).congr_of_eventuallyEq hbranch
lemma bernoulliLogisticSolution_hasDerivAt_of_neg_time
    (p : CM2Params) {u₀ t : ℝ} (ht : t < 0) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s)
      (bernoulliLogisticSolutionDerivative p u₀ t) t := by
  let c : ℝ := p.a - p.b * u₀ ^ p.α
  have hbranch :
      (fun s : ℝ => bernoulliLogisticSolution p u₀ s) =ᶠ[𝓝 t]
        (fun s : ℝ => u₀ * Real.exp (c * s)) := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    simp [bernoulliLogisticSolution_of_neg p u₀ s hs, c]
  have hneg :
      HasDerivAt (fun s : ℝ => u₀ * Real.exp (c * s))
        (u₀ * Real.exp (c * t) * c) t := by
    have h := (((hasDerivAt_id t).const_mul c).exp).const_mul u₀
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  simpa [bernoulliLogisticSolutionDerivative, not_le.mpr ht, c, mul_comm, mul_left_comm,
    mul_assoc] using hneg.congr_of_eventuallyEq hbranch
lemma bernoulliLogisticSolution_hasDerivAt_zero
    (p : CM2Params) {u₀ : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s)
      (bernoulliLogisticSolutionDerivative p u₀ 0) 0 := by
  let d : ℝ := bernoulliLogisticInitialDerivative p u₀
  let c : ℝ := p.a - p.b * u₀ ^ p.α
  have hforward0 : bernoulliLogisticForward p u₀ 0 = u₀ :=
    bernoulliLogisticForward_zero p hu₀
  have hderiv_def : bernoulliLogisticSolutionDerivative p u₀ 0 = d := by
    simp [bernoulliLogisticSolutionDerivative, bernoulliLogisticInitialDerivative,
      hforward0, d]
  have hforward_deriv :
      HasDerivAt (fun s : ℝ => bernoulliLogisticForward p u₀ s) d 0 := by
    simpa [bernoulliLogisticInitialDerivative, hforward0, d] using
      (bernoulliLogisticForward_hasDerivAt p ha hb hu₀ (le_rfl : 0 ≤ (0 : ℝ)))
  have hright :
      HasDerivWithinAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s) d
        (Ici (0 : ℝ)) 0 := by
    refine hforward_deriv.hasDerivWithinAt.congr ?_ ?_
    · intro s hs
      exact bernoulliLogisticSolution_of_nonneg p u₀ s hs
    · exact bernoulliLogisticSolution_of_nonneg p u₀ 0 le_rfl
  have hnegative_deriv :
      HasDerivAt (fun s : ℝ => u₀ * Real.exp (c * s)) d 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul c).exp).const_mul u₀
    simpa [bernoulliLogisticInitialDerivative, c, d, mul_comm, mul_left_comm, mul_assoc] using h
  have hleft :
      HasDerivWithinAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s) d
        (Iic (0 : ℝ)) 0 := by
    refine hnegative_deriv.hasDerivWithinAt.congr ?_ ?_
    · intro s hs
      by_cases hs0 : s = 0
      · subst s
        simp [bernoulliLogisticSolution, hforward0, c]
      · have hsneg : s < 0 := lt_of_le_of_ne hs hs0
        simp [bernoulliLogisticSolution_of_neg p u₀ s hsneg, c]
    · simp [bernoulliLogisticSolution, hforward0, c]
  have hunion : Iic (0 : ℝ) ∪ Ici (0 : ℝ) = univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      by_cases hx : x ≤ 0
      · exact Or.inl hx
      · exact Or.inr (le_of_lt (not_le.mp hx))
  have hboth :
      HasDerivWithinAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s) d
        (Iic (0 : ℝ) ∪ Ici (0 : ℝ)) 0 :=
    hleft.union hright
  have hAt :
      HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s) d 0 := by
    rw [← hasDerivWithinAt_univ]
    simpa [hunion] using hboth
  simpa [hderiv_def] using hAt
lemma bernoulliLogisticSolution_hasDerivAt
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s)
      (bernoulliLogisticSolutionDerivative p u₀ t) t := by
  by_cases ht_pos : 0 < t
  · have hsol_t :
        bernoulliLogisticSolution p u₀ t =
          bernoulliLogisticForward p u₀ t :=
      bernoulliLogisticSolution_of_nonneg p u₀ t ht_pos.le
    simpa [bernoulliLogisticSolutionDerivative, ht_pos.le, hsol_t] using
      bernoulliLogisticSolution_hasDerivAt_of_pos_time p ha hb hu₀ ht_pos
  · have ht_le : t ≤ 0 := le_of_not_gt ht_pos
    by_cases ht_zero : t = 0
    · subst t
      exact bernoulliLogisticSolution_hasDerivAt_zero p ha hb hu₀
    · have ht_neg : t < 0 := lt_of_le_of_ne ht_le ht_zero
      exact bernoulliLogisticSolution_hasDerivAt_of_neg_time p ht_neg
lemma bernoulliLogisticSolution_le_max_of_nonneg_time
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    bernoulliLogisticSolution p u₀ t ≤
      max u₀ ((p.a / p.b) ^ (1 / p.α)) := by
  set K : ℝ := (p.a / p.b) ^ (1 / p.α)
  set D : ℝ := bernoulliLogisticDenominator p u₀ t
  set c : ℝ := u₀ ^ (-p.α)
  set q : ℝ := p.b / p.a
  set w : ℝ := bernoulliLogisticWeight p t
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  have hD_pos : 0 < D := by
    simpa [D] using
      bernoulliLogisticDenominator_pos_of_nonneg_time p ha hb hu₀ ht
  have hc_pos : 0 < c := by
    simpa [c] using Real.rpow_pos_of_pos hu₀ (-p.α)
  have hq_pos : 0 < q := by
    simpa [q] using div_pos hb ha
  have hK_pos : 0 < K := by
    simpa [K] using Real.rpow_pos_of_pos (div_pos ha hb) (1 / p.α)
  have hw_pos : 0 < w := by
    simpa [w, bernoulliLogisticWeight, mul_assoc] using
      (Real.exp_pos (-(p.α * p.a) * t))
  have harg_nonpos : -(p.α * p.a) * t ≤ 0 := by
    have hprod : 0 ≤ (p.α * p.a) * t :=
      mul_nonneg (mul_nonneg p.hα.le ha.le) ht
    linarith
  have hw_le_one : w ≤ 1 := by
    simpa [w, bernoulliLogisticWeight] using Real.exp_le_one_iff.mpr harg_nonpos
  have hD_eq : D = c * w + q * (1 - w) := by
    simp [D, c, q, w, bernoulliLogisticDenominator]
    ring
  have hK_pow_neg :
      K ^ (-p.α) = q := by
    change ((p.a / p.b) ^ (1 / p.α)) ^ (-p.α) = q
    rw [← Real.rpow_mul (div_pos ha hb).le]
    have hmul : (1 / p.α) * (-p.α) = -1 := by
      field_simp [hα_ne]
    rw [hmul, Real.rpow_neg_one]
    change (p.a / p.b)⁻¹ = p.b / p.a
    field_simp [ne_of_gt ha, ne_of_gt hb]
  have hq_back :
      q ^ (-1 / p.α) = K := by
    rw [← hK_pow_neg]
    rw [← Real.rpow_mul hK_pos.le]
    have hmul : (-p.α) * (-1 / p.α) = 1 := by
      field_simp [hα_ne]
    rw [hmul, Real.rpow_one]
  have hc_back :
      c ^ (-1 / p.α) = u₀ := by
    change (u₀ ^ (-p.α)) ^ (-1 / p.α) = u₀
    rw [← Real.rpow_mul hu₀.le]
    have hmul : (-p.α) * (-1 / p.α) = 1 := by
      field_simp [hα_ne]
    rw [hmul, Real.rpow_one]
  have hneg_alpha : -p.α ≤ 0 := by linarith [p.hα]
  have hneg_inv_alpha : -1 / p.α ≤ 0 := by
    have hnonneg : 0 ≤ 1 / p.α := (div_pos zero_lt_one p.hα).le
    rw [show -1 / p.α = -(1 / p.α) by ring]
    exact neg_nonpos.mpr hnonneg
  have hsolution_eq :
      bernoulliLogisticSolution p u₀ t = D ^ (-1 / p.α) := by
    rw [bernoulliLogisticSolution_of_nonneg p u₀ t ht]
    simp [bernoulliLogisticForward, D]
  by_cases huK : u₀ ≤ K
  · have hq_le_c : q ≤ c := by
      have hpow := Real.rpow_le_rpow_of_nonpos hu₀ huK hneg_alpha
      simpa [hK_pow_neg, c] using hpow
    have hD_ge_q : q ≤ D := by
      rw [hD_eq]
      calc
        q = q * w + q * (1 - w) := by ring
        _ ≤ c * w + q * (1 - w) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hq_le_c hw_pos.le) (le_refl _)
    have hmain : D ^ (-1 / p.α) ≤ q ^ (-1 / p.α) :=
      Real.rpow_le_rpow_of_nonpos hq_pos hD_ge_q hneg_inv_alpha
    calc
      bernoulliLogisticSolution p u₀ t = D ^ (-1 / p.α) := hsolution_eq
      _ ≤ q ^ (-1 / p.α) := hmain
      _ = K := hq_back
      _ ≤ max u₀ K := le_max_right _ _
  · have hK_le_u : K ≤ u₀ := le_of_not_ge huK
    have hc_le_q : c ≤ q := by
      have hpow := Real.rpow_le_rpow_of_nonpos hK_pos hK_le_u hneg_alpha
      simpa [hK_pow_neg, c] using hpow
    have hD_ge_c : c ≤ D := by
      rw [hD_eq]
      calc
        c = c * w + c * (1 - w) := by ring
        _ ≤ c * w + q * (1 - w) := by
          exact add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_right hc_le_q (sub_nonneg.mpr hw_le_one))
    have hmain : D ^ (-1 / p.α) ≤ c ^ (-1 / p.α) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hD_ge_c hneg_inv_alpha
    calc
      bernoulliLogisticSolution p u₀ t = D ^ (-1 / p.α) := hsolution_eq
      _ ≤ c ^ (-1 / p.α) := hmain
      _ = u₀ := hc_back
      _ ≤ max u₀ K := le_max_left _ _
lemma bernoulliLogisticWeight_tendsto_atTop
    (p : CM2Params) (ha : 0 < p.a) :
    Tendsto (fun t : ℝ => bernoulliLogisticWeight p t) atTop (𝓝 0) := by
  have hcoef : -(p.α * p.a) < 0 := by
    linarith [mul_pos p.hα ha]
  have hlin : Tendsto (fun t : ℝ => -(p.α * p.a) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg hcoef
  change Tendsto (fun t : ℝ => Real.exp (-(p.α * p.a) * t)) atTop (𝓝 0)
  exact Real.tendsto_exp_atBot.comp hlin
lemma bernoulliLogisticDenominator_tendsto_atTop
    (p : CM2Params) (u₀ : ℝ) (ha : 0 < p.a) :
    Tendsto (fun t : ℝ => bernoulliLogisticDenominator p u₀ t)
      atTop (𝓝 (p.b / p.a)) := by
  have hweight := bernoulliLogisticWeight_tendsto_atTop p ha
  have hterm :
      Tendsto (fun t : ℝ =>
        (u₀ ^ (-p.α) - p.b / p.a) * bernoulliLogisticWeight p t)
        atTop (𝓝 0) := by
    simpa using hweight.const_mul (u₀ ^ (-p.α) - p.b / p.a)
  simpa [bernoulliLogisticDenominator] using hterm.const_add (p.b / p.a)
lemma logisticEquilibrium_rpow_inv
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b) :
    (p.b / p.a) ^ (-1 / p.α) =
      (p.a / p.b) ^ (1 / p.α) := by
  rw [show -1 / p.α = -(1 / p.α) by ring]
  rw [Real.rpow_neg_eq_inv_rpow]
  congr 1
  field_simp [ne_of_gt ha, ne_of_gt hb]
lemma bernoulliLogisticForward_tendsto_atTop
    (p : CM2Params) (u₀ : ℝ) (ha : 0 < p.a) (hb : 0 < p.b) :
    Tendsto (fun t : ℝ => bernoulliLogisticForward p u₀ t)
      atTop (𝓝 ((p.a / p.b) ^ (1 / p.α))) := by
  have hden := bernoulliLogisticDenominator_tendsto_atTop p u₀ ha
  have hq_ne : p.b / p.a ≠ 0 := ne_of_gt (div_pos hb ha)
  have hrpow :
      Tendsto (fun t : ℝ => (bernoulliLogisticDenominator p u₀ t) ^ (-1 / p.α))
        atTop (𝓝 ((p.b / p.a) ^ (-1 / p.α))) :=
    hden.rpow_const (Or.inl hq_ne)
  simpa [bernoulliLogisticForward, logisticEquilibrium_rpow_inv p ha hb] using hrpow
theorem bernoulliLogisticSolution_tendsto_atTop
    (p : CM2Params) {u₀ : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (_hu₀ : 0 < u₀) :
    Tendsto (fun t : ℝ => bernoulliLogisticSolution p u₀ t)
      atTop (𝓝 ((p.a / p.b) ^ (1 / p.α))) := by
  have hbranch :
      (fun t : ℝ => bernoulliLogisticSolution p u₀ t) =ᶠ[atTop]
        (fun t : ℝ => bernoulliLogisticForward p u₀ t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact bernoulliLogisticSolution_of_nonneg p u₀ t ht
  exact (bernoulliLogisticForward_tendsto_atTop p u₀ ha hb).congr' hbranch.symm
end Chemotaxis.Paper2
end
end

section
open Filter Topology
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- If an eventually lower comparison function tends to `L`, then `liminf z`
is at least `L`, provided `z` is frequently upper-bounded. -/
theorem le_liminf_of_eventually_tendsto_lower
    {Y z : ℝ → ℝ} {L : ℝ}
    (hY : Tendsto Y atTop (𝓝 L))
    (hle : ∀ᶠ t in atTop, Y t ≤ z t)
    (hcobdd : IsCoboundedUnder GE.ge atTop z) :
    L ≤ Filter.liminf z atTop := by
  have hlow_ev : ∀ᶠ t in atTop, L - 1 ≤ z t := by
    have hYlow : ∀ᶠ t in atTop, L - 1 < Y t :=
      hY (Ioi_mem_nhds (by linarith : L - 1 < L))
    filter_upwards [hYlow, hle] with t hyt htz
    exact le_trans (le_of_lt hyt) htz
  have hbdd : IsBoundedUnder GE.ge atTop z :=
    isBoundedUnder_of_eventually_ge hlow_ev
  rw [Filter.le_liminf_iff' hcobdd hbdd]
  intro y hy
  have hYgt : ∀ᶠ t in atTop, y < Y t :=
    hY (Ioi_mem_nhds hy)
  filter_upwards [hYgt, hle] with t hyt htz
  exact le_trans (le_of_lt hyt) htz
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
theorem strict_logistic_subsolution_le_of_local_RightLowerDiniGE
    {q qη : CM2Params} {z F : ℝ → ℝ} {η y0 T0 T : ℝ}
    (hqηa : 0 < qη.a) (hqηb : 0 < qη.b)
    (hη : 0 < η) (hqηa_eq : qη.a = q.a - η)
    (hqηb_eq : qη.b = q.b) (hqηα_eq : qη.α = q.α)
    (hcarry_le_one : (qη.a / qη.b) ^ (1 / qη.α) ≤ 1)
    (hy0 : 0 < y0)
    (hy0_le_carry : y0 ≤ (qη.a / qη.b) ^ (1 / qη.α))
    (hlocal : ∀ y, 0 < y → y ≤ 1 →
      q.a * y - q.b * y ^ (1 + q.α) ≤ F y)
    (hcont : ContinuousOn z (Set.Icc T0 T))
    (hD : RightLowerDiniGE z F (Set.Ioi 0))
    (hT0 : 0 < T0) (hinit : y0 ≤ z T0) :
    ∀ t ∈ Set.Icc T0 T,
      bernoulliLogisticSolution qη y0 (t - T0) ≤ z t := by
  let Y : ℝ → ℝ := fun t =>
    bernoulliLogisticSolution qη y0 (t - T0)
  have hYpos : ∀ t, 0 < Y t := by
    intro t
    exact bernoulliLogisticSolution_pos qη hqηa hqηb hy0
  have hYle_one : ∀ t, T0 ≤ t → Y t ≤ 1 := by
    intro t ht
    have hle := bernoulliLogisticSolution_le_max_of_nonneg_time
      qη hqηa hqηb hy0 (sub_nonneg.mpr ht)
    have hmax : max y0 ((qη.a / qη.b) ^ (1 / qη.α)) =
        (qη.a / qη.b) ^ (1 / qη.α) :=
      max_eq_right hy0_le_carry
    rw [hmax] at hle
    exact hle.trans hcarry_le_one
  have hYderiv : ∀ x,
      HasDerivAt (fun t => -Y t)
        (-(bernoulliLogisticSolutionDerivative qη y0 (x - T0))) x := by
    intro x
    have hbase := bernoulliLogisticSolution_hasDerivAt
      qη hqηa hqηb hy0 (t := x - T0)
    have hshift : HasDerivAt (fun t : ℝ => t - T0) 1 x :=
      (hasDerivAt_id x).sub_const T0
    have hsimpa := (hbase.comp x hshift).neg
    simp only [mul_one, Y] at hsimpa ⊢; exact hsimpa
  have hfa : -z T0 ≤ -Y T0 := by
    have hY0 : Y T0 = y0 := by
      have hzero : T0 - T0 = 0 := by ring
      change bernoulliLogisticSolution qη y0 (T0 - T0) = y0
      rw [hzero, bernoulliLogisticSolution_of_nonneg qη y0 0 le_rfl]
      exact bernoulliLogisticForward_zero qη hy0
    linarith
  have hf' : ∀ x ∈ Set.Ico T0 T, ∀ r, -F (z x) < r →
      ∃ᶠ s in 𝓝[>] x, slope (fun t => -z t) x s < r := by
    intro x hx r hr
    have hxpos : x ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hT0 hx.1
    have hd := hD x hxpos r hr
    exact hd.mono (fun s hs => by
      simpa [slope_def_field, div_eq_inv_mul, sub_eq_add_neg,
        add_comm, add_left_comm, add_assoc, mul_comm] using hs)
  have hbound : ∀ x ∈ Set.Ico T0 T, (fun t => -z t) x = -Y x →
      -F (z x) <
        -(bernoulliLogisticSolutionDerivative qη y0 (x - T0)) := by
    intro x hx heq
    have hxnonneg : 0 ≤ x - T0 := by linarith [hx.1]
    have hderiv_eq :
        bernoulliLogisticSolutionDerivative qη y0 (x - T0) =
          Y x * (qη.a - qη.b * (Y x) ^ qη.α) := by
      simp [Y, bernoulliLogisticSolutionDerivative, hxnonneg,
        bernoulliLogisticSolution_of_nonneg]
    have hzy : z x = Y x := by linarith
    have hYone : Y x ≤ 1 := hYle_one x hx.1
    have hdom := hlocal (Y x) (hYpos x) hYone
    have hpow : Y x * (q.b * (Y x) ^ q.α) =
        q.b * (Y x) ^ (1 + q.α) := by
      rw [Real.rpow_add (hYpos x) 1 q.α, Real.rpow_one]
      ring
    have hstrict : 0 < η * Y x := mul_pos hη (hYpos x)
    rw [hzy, hderiv_eq, hqηa_eq, hqηb_eq, hqηα_eq]
    rw [← hpow] at hdom
    nlinarith
  have hcmp := image_le_of_liminf_slope_right_lt_deriv_boundary
    (f := fun t => -z t) (f' := fun t => -F (z t))
    (a := T0) (b := T) hcont.neg hf' hfa hYderiv hbound
  intro t ht
  have := hcmp ht
  linarith
theorem local_logistic_liminf_ge_of_RightLowerDiniGE
    {q qη : CM2Params} {z F : ℝ → ℝ} {η y0 T0 : ℝ}
    (hqηa : 0 < qη.a) (hqηb : 0 < qη.b)
    (hη : 0 < η) (hqηa_eq : qη.a = q.a - η)
    (hqηb_eq : qη.b = q.b) (hqηα_eq : qη.α = q.α)
    (hcarry_le_one : (qη.a / qη.b) ^ (1 / qη.α) ≤ 1)
    (hy0 : 0 < y0)
    (hy0_le_carry : y0 ≤ (qη.a / qη.b) ^ (1 / qη.α))
    (hlocal : ∀ y, 0 < y → y ≤ 1 →
      q.a * y - q.b * y ^ (1 + q.α) ≤ F y)
    (hcont : ∀ T, T0 ≤ T → ContinuousOn z (Set.Icc T0 T))
    (hD : RightLowerDiniGE z F (Set.Ioi 0))
    (hT0 : 0 < T0) (hinit : y0 ≤ z T0)
    (hcobdd : IsCoboundedUnder GE.ge atTop z) :
    (qη.a / qη.b) ^ (1 / qη.α) ≤ Filter.liminf z atTop := by
  let Y : ℝ → ℝ := fun t =>
    bernoulliLogisticSolution qη y0 (t - T0)
  have hle : ∀ᶠ t in atTop, Y t ≤ z t := by
    filter_upwards [eventually_ge_atTop T0] with t ht
    exact strict_logistic_subsolution_le_of_local_RightLowerDiniGE
      hqηa hqηb hη hqηa_eq hqηb_eq hqηα_eq hcarry_le_one
      hy0 hy0_le_carry hlocal (hcont t ht) hD hT0 hinit t
      (Set.right_mem_Icc.mpr ht)
  have hshift : Tendsto (fun t : ℝ => t - T0) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-T0) tendsto_id
  have hY : Tendsto Y atTop
      (𝓝 ((qη.a / qη.b) ^ (1 / qη.α))) :=
    (bernoulliLogisticSolution_tendsto_atTop qη hqηa hqηb hy0).comp
      hshift
  exact le_liminf_of_eventually_tendsto_lower hY hle hcobdd
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
theorem generalMScalarDelta_pos {p : CM2Params} (hm : 1 < p.m) :
    0 < generalMScalarDelta p := by
  exact lt_min (sub_pos.mpr hm) p.hα
theorem generalMScalar_inv_delta {p : CM2Params} (hm : 1 < p.m) :
    1 / generalMScalarDelta p =
      max (1 / (p.m - 1)) (1 / p.α) := by
  by_cases hle : p.m - 1 ≤ p.α
  · have hinv : 1 / p.α ≤ 1 / (p.m - 1) :=
      one_div_le_one_div_of_le (sub_pos.mpr hm) hle
    rw [generalMScalarDelta, min_eq_left hle, max_eq_left hinv]
  · have hle' : p.α ≤ p.m - 1 := le_of_not_ge hle
    have hinv : 1 / (p.m - 1) ≤ 1 / p.α :=
      one_div_le_one_div_of_le p.hα hle'
    rw [generalMScalarDelta, min_eq_right hle', max_eq_right hinv]
theorem generalMScalarThreshold_eq_theorem21Part3LowerU
    {p : CM2Params} (hm : 1 < p.m) :
    generalMScalarThreshold p = theorem21Part3LowerU p := by
  rw [generalMScalarThreshold, theorem21Part3LowerU,
    generalMScalarLossCoeff, generalMScalar_inv_delta hm]
  rfl
theorem generalMScalarLossCoeff_pos
    {p : CM2Params} (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hβ : 1 ≤ p.β) :
    0 < generalMScalarLossCoeff p := by
  have hTheta : 0 < Theta_beta (p.β - 1) :=
    Theta_beta_pos_of_nonneg (by linarith)
  have hC : 0 < generalMChemLoss p := by
    exact mul_pos (mul_pos hχ0 p.hμ) hTheta
  exact add_pos hb hC
theorem generalM_logistic_dominates_single_power_on_unit
    {p : CM2Params} (hm : 1 < p.m) (hχ0 : 0 < p.χ₀)
    (hβ : 1 ≤ p.β) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    p.a * y - generalMScalarLossCoeff p *
        y ^ (1 + generalMScalarDelta p) ≤
      generalMLogisticRhs p y := by
  have _ := hm
  have hδα : generalMScalarDelta p ≤ p.α := min_le_right _ _
  have hδm : generalMScalarDelta p ≤ p.m - 1 := min_le_left _ _
  have hpowα : y ^ (1 + p.α) ≤ y ^ (1 + generalMScalarDelta p) :=
    Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
  have hpowm : y ^ p.m ≤ y ^ (1 + generalMScalarDelta p) :=
    Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
  have hTheta : 0 < Theta_beta (p.β - 1) :=
    Theta_beta_pos_of_nonneg (by linarith)
  have hC : 0 ≤ generalMChemLoss p :=
    (mul_pos (mul_pos hχ0 p.hμ) hTheta).le
  have hbpow := mul_le_mul_of_nonneg_left hpowα p.hb
  have hCpow := mul_le_mul_of_nonneg_left hpowm hC
  simp only [generalMScalarLossCoeff, generalMLogisticRhs] at ⊢
  nlinarith
end
end Chemotaxis.Paper3
end

open Filter Topology
open Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {p : CM2Params} {z : ℝ → ℝ} {T0 : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hm : 1 < p.m) (hβ : 1 ≤ p.β)
    (hcont : ∀ T, T0 ≤ T → ContinuousOn z (Set.Icc T0 T))
    (hD : RightLowerDiniGE z (generalMLogisticRhs p) (Set.Ioi 0))
    (hT0 : 0 < T0) (hz0 : 0 < z T0)
    (hcobdd : IsCoboundedUnder GE.ge atTop z) :
    theorem21Part3LowerU p ≤ Filter.liminf z atTop := by
  let d : ℝ := generalMScalarDelta p
  let B : ℝ := generalMScalarLossCoeff p
  let s : ℝ := min 1 (p.a / B)
  let θ : ℝ := s ^ (1 / d)
  have hd : 0 < d := by simpa [d] using generalMScalarDelta_pos hm
  have hB : 0 < B := by
    simpa [B] using generalMScalarLossCoeff_pos hb hχ0 hβ
  have hs : 0 < s := by
    exact lt_min zero_lt_one (div_pos ha hB)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsratio : s ≤ p.a / B := min_le_right _ _
  have hθ : 0 < θ := Real.rpow_pos_of_pos hs _
  have hθ1 : θ ≤ 1 := by
    have h := Real.rpow_le_rpow hs.le hs1 (one_div_nonneg.mpr hd.le)
    simpa [θ] using h
  have hθpow : θ ^ d = s := by
    dsimp [θ]
    rw [← Real.rpow_mul hs.le, one_div_mul_cancel (ne_of_gt hd),
      Real.rpow_one]
  have hsubthreshold : ∀ ell : ℝ, 0 < ell → ell < θ →
      ell ≤ Filter.liminf z atTop := by
    intro ell hell hellθ
    have hell1 : ell ≤ 1 := (le_of_lt hellθ).trans hθ1
    have hellpow : ell ^ d < s := by
      have h := Real.rpow_lt_rpow hell.le hellθ hd
      rwa [hθpow] at h
    have hBs_le_a : B * s ≤ p.a := by
      have hmul := mul_le_mul_of_nonneg_left hsratio hB.le
      have hcancel : B * (p.a / B) = p.a := by
        field_simp [ne_of_gt hB]
      rwa [hcancel] at hmul
    have hBell_lt_a : B * ell ^ d < p.a := by
      have hmul := mul_lt_mul_of_pos_left hellpow hB
      exact hmul.trans_le hBs_le_a
    let q : CM2Params :=
      { N := p.N, hN := p.hN, α := d, γ := p.γ, m := p.m,
        μ := p.μ, ν := p.ν, χ₀ := p.χ₀, a := p.a, b := B, β := p.β,
        hα := hd, hγ := p.hγ, hm := p.hm, hμ := p.hμ, hν := p.hν,
        ha := ha.le, hb := hB.le, hβ := p.hβ }
    let qell : CM2Params :=
      { N := p.N, hN := p.hN, α := d, γ := p.γ, m := p.m,
        μ := p.μ, ν := p.ν, χ₀ := p.χ₀,
        a := B * ell ^ d, b := B, β := p.β,
        hα := hd, hγ := p.hγ, hm := p.hm, hμ := p.hμ, hν := p.hν,
        ha := (mul_pos hB (Real.rpow_pos_of_pos hell _)).le,
        hb := hB.le, hβ := p.hβ }
    let eta : ℝ := p.a - B * ell ^ d
    have heta : 0 < eta := by dsimp [eta]; linarith
    have hqella : 0 < qell.a := by
      dsimp [qell]
      exact mul_pos hB (Real.rpow_pos_of_pos hell _)
    have hqellb : 0 < qell.b := by simpa [qell] using hB
    have hcarry : (qell.a / qell.b) ^ (1 / qell.α) = ell := by
      have hdiv : qell.a / qell.b = ell ^ d := by
        dsimp [qell]
        field_simp [ne_of_gt hB]
      rw [hdiv]
      change (ell ^ d) ^ (1 / d) = ell
      rw [← Real.rpow_mul hell.le, one_div, mul_inv_cancel₀ (ne_of_gt hd),
        Real.rpow_one]
    let y0 : ℝ := min (z T0) ell
    have hy0 : 0 < y0 := lt_min hz0 hell
    have hy0le : y0 ≤ (qell.a / qell.b) ^ (1 / qell.α) := by
      rw [hcarry]
      exact min_le_right _ _
    have hinit : y0 ≤ z T0 := min_le_left _ _
    have hlocal : ∀ y, 0 < y → y ≤ 1 →
        q.a * y - q.b * y ^ (1 + q.α) ≤ generalMLogisticRhs p y := by
      intro y hy hyone
      simpa [q, d, B] using
        generalM_logistic_dominates_single_power_on_unit hm hχ0 hβ hy hyone
    have hlim := local_logistic_liminf_ge_of_RightLowerDiniGE
      (q := q) (qη := qell) (z := z) (F := generalMLogisticRhs p)
      (η := eta) (y0 := y0) (T0 := T0)
      hqella hqellb heta (by simp [qell, q, eta])
      (by simp [qell, q]) (by simp [qell, q])
      (by rw [hcarry]; exact hell1) hy0 hy0le hlocal hcont hD hT0 hinit hcobdd
    rwa [hcarry] at hlim
  have hθlim : θ ≤ Filter.liminf z atTop := by
    refine le_of_forall_pos_le_add ?_
    intro eps heps
    let r : ℝ := min (θ / 2) (eps / 2)
    let ell : ℝ := θ - r
    have hr : 0 < r := by simp [r, hθ, heps]
    have hrθ : r ≤ θ / 2 := min_le_left _ _
    have hreps : r ≤ eps / 2 := min_le_right _ _
    have hell : 0 < ell := by dsimp [ell]; linarith
    have hellθ : ell < θ := by dsimp [ell]; linarith
    have hle := hsubthreshold ell hell hellθ
    dsimp [ell] at hle
    linarith
  have hthreshold : generalMScalarThreshold p = θ := by
    rfl
  rw [← generalMScalarThreshold_eq_theorem21Part3LowerU hm, hthreshold]
  exact hθlim
