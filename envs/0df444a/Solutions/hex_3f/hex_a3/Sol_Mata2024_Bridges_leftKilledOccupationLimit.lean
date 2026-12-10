-- Prove2me | solution 1 for Mata2024.Bridges.leftKilledOccupationLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:09:54.673575+00:00
-- url     : https://prove2.me/submissions/e6e78dfa-4767-474b-93e4-2bedcb1b59a7

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α C a : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 a)) (hba : ∀ n, b n < a)
    (D : ℝ≥0 → Ω → ℝ) (T : Ω → WithTop ℝ≥0) (Tn : ℕ → Ω → WithTop ℝ≥0)
    (hT : ∀ ω, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)))
    (hle : ∀ ω n, Tn n ω ≤ T ω)
    (hD : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < T ω → D s ω < a)
    (f g : ℝ → ℝ) (hfC : ∀ y, ‖f y‖ ≤ C)
    (hfg : ∀ y > 0, Tendsto f (𝓝[<] y) (𝓝 (g y)))
    (hY : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1))
    (hTm : ∀ n, Measurable (fun ω => (Tn n ω : ℝ≥0∞))) (hf : Measurable f) :
    let μ := P.prod (volume.restrict (Ici (0:ℝ)))
    let K (z : ℝ) (U : Ω → WithTop ℝ≥0) (u : ℝ→ℝ) (p : Ω×ℝ) :=
      if (p.2.toNNReal : WithTop ℝ≥0) < U p.1 then
        Real.exp (-α*p.2)*u (z-D p.2.toNNReal p.1) else 0
    Tendsto (fun n => ∫ p, K (b n) (Tn n) f p ∂μ) atTop (𝓝 (∫ p, K a T g p ∂μ)) := by
  dsimp only
  let μ := volume.restrict (Ici (0:ℝ))
  let K (z : ℝ) (U : Ω → WithTop ℝ≥0) (u : ℝ→ℝ) (p : Ω×ℝ) :=
    if (p.2.toNNReal : WithTop ℝ≥0) < U p.1 then
      Real.exp (-α*p.2)*u (z-D p.2.toNNReal p.1) else 0
  have hexp : Integrable (fun t : ℝ => Real.exp (-α*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0)
  have hBi : Integrable (fun p : Ω×ℝ => Real.exp (-α*p.2)*C) (P.prod μ) :=
    (hexp.mul_const C).comp_snd P
  have hm (n : ℕ) : Measurable (K (b n) (Tn n) f) := by
    have hτ : Measurable (fun p : Ω×ℝ => (p.2.toNNReal : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
    have hlt : MeasurableSet {p : Ω×ℝ | (p.2.toNNReal : ℝ≥0∞) < (Tn n p.1 : ℝ≥0∞)} :=
      measurableSet_lt hτ ((hTm n).comp measurable_fst)
    exact Measurable.ite hlt (((measurable_snd.const_mul (-α)).exp).mul
      (hf.comp (measurable_const.sub hY))) measurable_const
  have hB (n : ℕ) (p : Ω×ℝ) : ‖K (b n) (Tn n) f p‖ ≤ Real.exp (-α*p.2)*C := by
    unfold K
    split_ifs
    · rw [norm_mul, Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hfC _) (Real.exp_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) hC
  have hDF : ∀ᵐ p ∂(P.prod μ), ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < T p.1 → D s p.1 < a :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ)).ae hD
  have hc : ∀ᵐ p ∂(P.prod μ),
      Tendsto (fun n => K (b n) (Tn n) f p) atTop (𝓝 (K a T g p)) := by
    filter_upwards [hDF] with p hp
    by_cases h : (p.2.toNNReal : WithTop ℝ≥0) < T p.1
    · have hEventually := (hT p.1).eventually (Ioi_mem_nhds h)
      have hd : 0 < a-D p.2.toNNReal p.1 := sub_pos.mpr (hp _ h)
      rw [show K a T g p = Real.exp (-α*p.2)*g (a-D p.2.toNNReal p.1) from if_pos h]
      have hShift : Tendsto (fun n => b n-D p.2.toNNReal p.1) atTop
          (𝓝[<] (a-D p.2.toNNReal p.1)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact hb.sub_const _
        · exact Eventually.of_forall (fun n => sub_lt_sub_right (hba n) _)
      have hP : Tendsto (fun n => Real.exp (-α*p.2)*f (b n-D p.2.toNNReal p.1)) atTop
          (𝓝 (Real.exp (-α*p.2)*g (a-D p.2.toNNReal p.1))) :=
        tendsto_const_nhds.mul ((hfg _ hd).comp hShift)
      refine hP.congr' ?_
      filter_upwards [hEventually] with n hn
      exact (if_pos hn).symm
    · rw [show K a T g p = 0 from if_neg h]
      refine tendsto_const_nhds.congr' (Eventually.of_forall (fun n => ?_))
      exact (if_neg (fun hn => h (hn.trans_le (hle p.1 n)))).symm
  exact tendsto_integral_filter_of_dominated_convergence (fun p : Ω×ℝ => Real.exp (-α*p.2)*C)
    (Eventually.of_forall (fun n => (hm n).aestronglyMeasurable))
    (Eventually.of_forall (fun n => ae_of_all _ (hB n))) hBi hc
