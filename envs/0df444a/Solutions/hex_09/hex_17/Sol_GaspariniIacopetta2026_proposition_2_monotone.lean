-- Prove2me | solution 1 for GaspariniIacopetta2026.proposition_2_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:39:06.44004+00:00
-- url     : https://prove2.me/submissions/391545cf-219b-49e7-a1c7-c3480129a8ca

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

open GaspariniIacopetta2026 Finset Filter
open scoped Topology

-- The published statement includes budget positivity; the feasible-direction proof
-- only uses feasibility of the minimizer. Keep the published binders verbatim.
set_option linter.unusedVariables false in
theorem solution {T : ℕ} (al Λ : ℝ) (a q ηopt : Fin T → ℝ) (hal : 0 < al)
    (hΛ : 0 < Λ) (ha : ∀ t, 0 < a t) (hq : ∀ t, 0 < q t)
    (hopt : IsMinOn (guaranteedCost al a q)
      {η | (∀ t, 0 < η t ∧ η t < q t) ∧ ∑ t, logShare (q t) (η t) ≤ Λ} ηopt)
    (hmem : (∀ t, 0 < ηopt t ∧ ηopt t < q t) ∧ ∑ t, logShare (q t) (ηopt t) ≤ Λ)
    (s t : Fin T) (hast : a s = a t) (hqst : q t < q s) :
    ηopt t < ηopt s := by
  classical
  let odds (i : Fin T) := ηopt i / (q i - ηopt i)
  let coeff (i : Fin T) := a i * ηopt i ^ (-al - 1)
  let marg (i : Fin T) := coeff i * (odds i - al)
  have hgap (i) : 0 < q i - ηopt i := sub_pos.mpr (hmem.1 i).2
  have hdir (d : Fin T → ℝ) (hd : ∑ i, d i ≤ 0) : 0 ≤ ∑ i, marg i * d i := by
    let E (i : Fin T) (u : ℝ) := q i - (q i - ηopt i) * Real.exp (-(d i * u))
    have hE0 (i) : E i 0 = ηopt i := by simp [E]
    have hdiff (i) : HasDerivAt (E i) ((q i - ηopt i) * d i) 0 := by
      have H := (((hasDerivAt_id (0 : ℝ)).const_mul (d i)).neg.exp.const_mul
        (q i - ηopt i)).const_sub (q i)
      simpa [E] using H
    have hcost (u : ℝ) : guaranteedCost al a q (fun i => E i u) =
        ∑ i, (a i / (q i - ηopt i)) * E i u ^ (-al) * Real.exp (d i * u) := by
      unfold guaranteedCost
      apply sum_congr rfl
      intro i _
      rw [show q i - E i u = (q i - ηopt i) * Real.exp (-(d i * u)) by dsimp [E]; ring, Real.exp_neg]
      field_simp [(hgap i).ne', (Real.exp_pos _).ne']
    have hdiffCost (i) : HasDerivAt
        (fun u => (a i / (q i - ηopt i)) * E i u ^ (-al) * Real.exp (d i * u)) (marg i * d i) 0 := by
      have hp := ((hdiff i).rpow_const (p := -al) (Or.inl (hE0 i ▸ (hmem.1 i).1.ne'))).const_mul
        (a i / (q i - ηopt i))
      have H := hp.mul (((hasDerivAt_id (0 : ℝ)).const_mul (d i)).exp)
      convert H using 1 <;> try rfl
      simp only [id_eq, hE0, mul_zero, Real.exp_zero, one_mul, mul_one]
      have hpow : ηopt i ^ (-al) = ηopt i ^ (-al-1) * ηopt i := by
        rw [← Real.rpow_add_one (hmem.1 i).1.ne']
        congr 1; ring
      rw [hpow]
      dsimp [marg, coeff, odds]
      field_simp [(hgap i).ne']
      ring
    have H := HasDerivAt.fun_sum (u := univ) (fun i _ => hdiffCost i)
    have Hfull : HasDerivAt (fun u => guaranteedCost al a q (fun i => E i u))
        (∑ i, marg i * d i) 0 := by
      simpa only [hcost] using H
    have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, 0 < E i u := by
      apply Filter.eventually_all.mpr
      intro i
      exact (hdiff i).continuousAt.tendsto.eventually_const_lt (hE0 i ▸ (hmem.1 i).1)
    apply ge_of_tendsto Hfull.tendsto_slope_zero_right
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu0
    have hu' : 0 < u := hu0
    have he (i) : E i u < q i := sub_lt_self _ (mul_pos (hgap i) (Real.exp_pos _))
    have share (i) : logShare (q i) (E i u) = logShare (q i) (ηopt i) + d i * u := by
      have h1 : 0 < 1 - ηopt i / q i := sub_pos.mpr ((div_lt_one (hq i)).mpr (hmem.1 i).2)
      unfold logShare
      rw [show 1 - E i u / q i = (1 - ηopt i / q i) * Real.exp (-(d i * u)) by
        dsimp [E]; field_simp [(hq i).ne']; ring,
        Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hfeas := isMinOn_iff.mp hopt (fun i => E i u) (by
      refine ⟨fun i => ⟨hu i, he i⟩, ?_⟩
      simp_rw [share]
      rw [sum_add_distrib, ← sum_mul]
      linarith [mul_nonpos_of_nonpos_of_nonneg hd hu'.le, hmem.2])
    simp only [zero_add, smul_eq_mul, hE0]
    exact mul_nonneg (inv_nonneg.mpr hu'.le) (sub_nonneg.mpr hfeas)
  have hneg : marg t ≤ 0 := by
    have H := hdir (fun i => if i = t then -1 else 0) (by simp)
    simpa [mul_ite] using H
  have horder : marg t ≤ marg s := by
    have H := hdir (fun i => (if i = s then 1 else 0) - (if i = t then 1 else 0))
      (by simp [sum_sub_distrib])
    simpa [mul_sub, mul_ite, sum_sub_distrib, sub_nonneg] using H
  have hcoeff i : 0 < coeff i := mul_pos (ha i) (Real.rpow_pos_of_pos (hmem.1 i).1 _)
  have hvt : odds t - al ≤ 0 := nonpos_of_mul_nonpos_right hneg (hcoeff t)
  by_contra! hrev
  have hv : odds s < odds t := by
    dsimp [odds]
    apply (div_lt_div_iff₀ (hgap s) (hgap t)).mpr
    nlinarith [mul_lt_mul_of_pos_left hqst (hmem.1 s).1,
      mul_le_mul_of_nonneg_right hrev (hq s).le]
  have hc : coeff t ≤ coeff s := by
    dsimp [coeff]; rw [hast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hmem.1 s).1 hrev (by linarith)) (ha t).le
  exact (not_lt_of_ge horder) ((mul_lt_mul_of_pos_left (sub_lt_sub_right hv al) (hcoeff s)).trans_le
    (mul_le_mul_of_nonpos_right hc hvt))
