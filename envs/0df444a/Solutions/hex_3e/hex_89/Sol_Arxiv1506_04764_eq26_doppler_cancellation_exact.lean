-- Prove2me | solution 1 for Arxiv1506_04764.eq26_doppler_cancellation_exact
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T18:19:38.255465+00:00
-- url     : https://prove2.me/submissions/2f7a9d50-5fae-4e55-b5cb-bc2babcc8410

import Mathlib
import Definitions.hex_87.hex_bc.Def_Arxiv1506_04764_Basic

open MeasureTheory Complex Arxiv1506_04764

private lemma dotProduct_sq_le (x y : V3) :
    (dotProduct x y) ^ 2 ≤ dotProduct x x * dotProduct y y := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
    sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

private lemma dotProduct_self_nonneg (x : V3) : 0 ≤ dotProduct x x := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma dotProduct_unitVec_self_le_one (x : V3) :
    dotProduct (unitVec x) (unitVec x) ≤ 1 := by
  dsimp only [unitVec, len]
  by_cases hx : dotProduct x x = 0
  · rw [hx]
    simp [dotProduct]
  · have hpos : 0 < dotProduct x x := lt_of_le_of_ne (dotProduct_self_nonneg x) (Ne.symm hx)
    have hsq : Real.sqrt (dotProduct x x) ^ 2 = dotProduct x x := Real.sq_sqrt hpos.le
    have hcalc : dotProduct ((Real.sqrt (dotProduct x x))⁻¹ • x)
        ((Real.sqrt (dotProduct x x))⁻¹ • x) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hne : Real.sqrt (dotProduct x x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      calc (Real.sqrt (dotProduct x x))⁻¹ * ((Real.sqrt (dotProduct x x))⁻¹ * dotProduct x x)
          = (Real.sqrt (dotProduct x x) ^ 2)⁻¹ * dotProduct x x := by ring
        _ = (dotProduct x x)⁻¹ * dotProduct x x := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    exact hcalc.le

private lemma one_sub_dot_unit_beta_pos (c : ℝ) (vs x : V3) (hc : 0 < c) (hvs : len vs < c) :
    0 < 1 - dotProduct (unitVec x) (betaVec c vs) := by
  have hbeta_sq : dotProduct (betaVec c vs) (betaVec c vs) < 1 := by
    dsimp only [betaVec]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hlen_nn : 0 ≤ len vs := Real.sqrt_nonneg _
    have hvs_sq : dotProduct vs vs = len vs ^ 2 := (Real.sq_sqrt (dotProduct_self_nonneg vs)).symm
    rw [hvs_sq]
    have hlt : len vs ^ 2 < c ^ 2 := by nlinarith
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    calc c⁻¹ * (c⁻¹ * len vs ^ 2) = len vs ^ 2 / c ^ 2 := by ring
      _ < c ^ 2 / c ^ 2 := div_lt_div_of_pos_right hlt hc2
      _ = 1 := div_self hc2.ne'
  have hcs := dotProduct_sq_le (unitVec x) (betaVec c vs)
  have hu := dotProduct_unitVec_self_le_one x
  have hnn := dotProduct_self_nonneg (betaVec c vs)
  have hsq_lt : (dotProduct (unitVec x) (betaVec c vs)) ^ 2 < 1 := by nlinarith
  nlinarith

theorem solution (lc Tc mu0 omega0 c : ℝ) (S : V3 → ℝ) (w : ℝ → ℂ)
    (vs r1 r2 : V3) (dt : ℝ)
    (hlc : 0 < lc) (hTc : 0 < Tc) (hmu0 : 0 < mu0) (homega0 : 0 < omega0) (hc : 0 < c)
    (hvs : len vs < c) (hS : ∀ r, 0 ≤ S r) :
    corrEq25Flat lc Tc mu0 omega0 c S w vs r1 r2 dt =
      ((lc ^ 3 / (2 * Real.pi * Tc) * (mu0 / (4 * Real.pi)) ^ 2 : ℝ) : ℂ) *
        ∫ r'', ((omega0 ^ 2 * S r'' / (len (r1 - r'') * len (r2 - r'')) /
            (1 - dotProduct (unitVec (r1 - r'')) (betaVec c vs)) : ℝ) : ℂ) *
          ∫ omega : ℝ, ((‖w omega‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (I * omega *
              ((-dt + dotProduct (r2 - r1) (unitVec (r1 - r'')) /
                (c * (1 - dotProduct (unitVec (r1 - r'')) (betaVec c vs))) : ℝ) : ℂ)) := by
  dsimp only [corrEq25Flat]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r'' => ?_)
  dsimp only
  set e := unitVec (r1 - r'')
  set beta := betaVec c vs
  set a := 1 - dotProduct e beta
  have ha : 0 < a := one_sub_dot_unit_beta_pos c vs (r1 - r'') hc hvs
  have ha_ne : a ≠ 0 := ha.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  set g : ℝ → ℂ := fun omega =>
    ((‖w omega‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (I * (omega : ℂ) *
        ((-dt + dotProduct (r2 - r1) e / (c * a) : ℝ) : ℂ))
  have hphase : ∀ omega : ℝ,
      -(I * (omega : ℂ) * (dt : ℂ)) +
        I * ((omega / c : ℝ) : ℂ) * ((dotProduct (r2 - r1 + dt • vs) e : ℝ) : ℂ) =
      I * ((omega * a : ℝ) : ℂ) * ((-dt + dotProduct (r2 - r1) e / (c * a) : ℝ) : ℂ) := by
    intro omega
    have hdot : dotProduct (r2 - r1 + dt • vs) e =
        dotProduct (r2 - r1) e + dt * c * dotProduct e beta := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      have hvs_beta : dotProduct vs e = c * dotProduct e beta := by
        dsimp only [beta, betaVec]
        rw [dotProduct_comm, dotProduct_smul, smul_eq_mul]
        field_simp [hc_ne]
      rw [hvs_beta]
      ring
    rw [hdot]
    have hreal : -(omega * dt) + (omega / c) * (dotProduct (r2 - r1) e + dt * c * dotProduct e beta) =
        (omega * a) * (-dt + dotProduct (r2 - r1) e / (c * a)) := by
      have ha1 : 1 - dotProduct e beta ≠ 0 := ha_ne
      dsimp only [a]
      field_simp [hc_ne, ha1]
      ring
    have hcast := congrArg (fun x : ℝ => I * (x : ℂ)) hreal
    push_cast at hcast ⊢
    linear_combination hcast
  have hinner :
      ∫ omega : ℝ, ((‖w (omega * a)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-(I * (omega : ℂ) * (dt : ℂ)) +
            I * ((omega / c : ℝ) : ℂ) * ((dotProduct (r2 - r1 + dt • vs) e : ℝ) : ℂ)) =
        ((a⁻¹ : ℝ) : ℂ) * ∫ omega : ℝ, g omega := by
    have heq : (fun omega : ℝ => ((‖w (omega * a)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-(I * (omega : ℂ) * (dt : ℂ)) +
            I * ((omega / c : ℝ) : ℂ) * ((dotProduct (r2 - r1 + dt • vs) e : ℝ) : ℂ))) =
        fun omega : ℝ => g (omega * a) := by
      funext omega
      dsimp only [g]
      rw [hphase omega]
    rw [heq]
    rw [Measure.integral_comp_mul_right g a]
    rw [abs_of_pos (inv_pos.mpr ha), Complex.real_smul]
  rw [hinner]
  rw [← mul_assoc]
  congr 1
  push_cast
  ring
