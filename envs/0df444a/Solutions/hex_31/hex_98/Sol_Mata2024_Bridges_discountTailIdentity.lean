-- Prove2me | solution 1 for Mata2024.Bridges.discountTailIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:31:29.849579+00:00
-- url     : https://prove2.me/submissions/75a924ac-6cff-4532-b911-d005bc7cb33c

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (k : ℝ → ℝ) (hk : Measurable k) (a b : ℝ) (ha : 0 < a)
    (hB : ∀ t, a ≤ k t ∧ k t ≤ b) :
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    ∀ t ≥ 0, IntegrableOn (fun u => k u*D u) (Ioi t) ∧
      (∫ u in Ioi t,k u*D u) = D t := by
  dsimp only
  let C (t : ℝ) := -(∫ u in (0:ℝ)..t,k u)
  let D (t : ℝ) := Real.exp (C t)
  let Q (t : ℝ) := k t*D t
  have hb : 0 ≤ b := ha.le.trans ((hB 0).1.trans (hB 0).2)
  have hkI (s t : ℝ) : IntervalIntegrable k volume s t := by
    refine intervalIntegrable_iff.mpr ?_
    letI : IsFiniteMeasure (volume.restrict (uIoc s t)) := ⟨by
      rw [Measure.restrict_apply_univ,show uIoc s t = Ioc (min s t) (max s t) from rfl,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound hk.aestronglyMeasurable b (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hB u).1)]
      exact (hB u).2)
  have hC (t : ℝ) (ht : 0 ≤ t) : C t ≤ -a*t := by
    have H := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hkI 0 t)
      (fun u _ => (hB u).1)
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
    dsimp [C]
    nlinarith
  have hLipC : LipschitzWith ⟨b,hb⟩ C := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    change |C x-C y| ≤ b*|x-y|
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (f := k) (C := b)
      (a := y) (b := x) (fun u _ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hB u).1)]
        exact (hB u).2)
    rw [Real.norm_eq_abs] at H
    have H' := intervalIntegral.integral_interval_sub_left (hkI 0 x) (hkI 0 y)
    dsimp [C]
    rw [neg_sub_neg,abs_sub_comm,H']
    exact H
  have hLipD : LipschitzOnWith ⟨b,hb⟩ D (Ici 0) := by
    have HE : LipschitzOnWith 1 Real.exp (Iic 0) :=
      (convex_Iic (0:ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x hx => by
          exact_mod_cast (show ‖Real.exp x‖ ≤ (1:ℝ) from by
            rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr hx))
    have HC : MapsTo C (Ici 0) (Iic 0) := fun x hx =>
      (hC x hx).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    refine (HE.dist_le_mul _ (HC hx) _ (HC hy)).trans ?_
    simpa only [NNReal.coe_one,one_mul] using hLipC.dist_le_mul x y
  have hBound (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q t ∧ Q t ≤ b*Real.exp (-a*t) := by
    exact ⟨mul_nonneg (ha.le.trans (hB t).1) (Real.exp_nonneg _),
      mul_le_mul (hB t).2 (Real.exp_le_exp.mpr (hC t ht))
        (Real.exp_nonneg _) hb⟩
  have hM : Measurable Q := hk.mul (Real.continuous_exp.measurable.comp hLipC.continuous.measurable)
  have hQ (t : ℝ) (ht : 0 ≤ t) : IntegrableOn Q (Ioi t) := by
    have hExp := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) t).const_mul b
    refine hExp.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have H := hBound u (ht.trans hu.le)
    rw [Real.norm_eq_abs,abs_of_nonneg H.1]
    exact H.2
  have hFinite (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      (∫ u in s..t,Q u) = D s-D t := by
    have Hsub : uIcc s t ⊆ Ici (0:ℝ) := by
      rw [uIcc_of_le hst]
      exact fun _ hx => hs.trans hx.1
    have hAC := (hLipD.mono Hsub).absolutelyContinuousOnInterval
    have HFTC := hAC.integral_deriv_eq_sub
    have He : ∫ u in s..t, deriv D u = ∫ u in s..t, -Q u := by
      rw [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst]
      apply integral_congr_ae
      have Hd := (hkI 0 t).ae_hasDerivAt_integral
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        Hd.filter_mono (ae_mono Measure.restrict_le_self)] with u hu hh
      have Hmem : u ∈ uIcc (0:ℝ) t := by
        rw [uIcc_of_le (hs.trans hst)]
        exact ⟨hs.trans hu.1.le,hu.2⟩
      have H0 : (0:ℝ) ∈ uIcc (0:ℝ) t := left_mem_uIcc
      have H := (Real.hasDerivAt_exp (C u)).comp u (hh Hmem 0 H0).neg
      change HasDerivAt D (Real.exp (C u)*(-k u)) u at H
      rw [H.deriv]
      unfold Q D
      ring
    rw [He,intervalIntegral.integral_neg] at HFTC
    linarith
  intro t ht
  refine ⟨hQ t ht,?_⟩
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (Eventually.of_forall (fun _ => Real.exp_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact Real.exp_le_exp.mpr (by simpa only [Function.comp_def,neg_mul,id_eq] using hC x hx)
  have hJ := intervalIntegral_tendsto_integral_Ioi t (hQ t ht) (l := atTop) (b := fun x : ℝ => x) tendsto_id
  have hOther : Tendsto (fun u : ℝ => ∫ s in t..u,Q s) atTop (𝓝 (D t)) := by
    have H : Tendsto (fun u => D t-D u) atTop (𝓝 (D t)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hDlim
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop t] with u hu
    exact (hFinite t u ht hu).symm
  exact tendsto_nhds_unique hJ hOther
