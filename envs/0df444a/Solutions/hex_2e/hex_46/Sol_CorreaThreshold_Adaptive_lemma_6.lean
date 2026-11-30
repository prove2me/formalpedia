-- Prove2me | solution 1 for CorreaThreshold.Adaptive.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T05:57:50.698789+00:00
-- url     : https://prove2.me/submissions/97311a69-2d29-4273-a93a-26a6eea75b7c


import Definitions.hex_d5.hex_0b.Def_CorreaThreshold_Adaptive_Setting

open CorreaThreshold.Adaptive MeasureTheory Set Filter
open scoped Topology

private noncomputable def rhs (β : ℝ) : ℝ → ℝ :=
  (fun u => u * Real.log u) - id - fun _ => β - 1

private theorem continuous_rhs (β : ℝ) : Continuous (rhs β) := by
  exact (Real.continuous_mul_log.sub continuous_id).sub (continuous_const (y := β - 1))

private theorem hasDeriv_rhs (β u : ℝ) (hu : 0 < u) :
    HasDerivAt (rhs β) (Real.log u) u := by
  change HasDerivAt (fun x => x * Real.log x - x - (β - 1)) (Real.log u) u
  simpa only [Pi.sub_apply, id_eq, add_sub_cancel_right] using
    ((Real.hasDerivAt_mul_log hu.ne').sub (hasDerivAt_id u)).sub_const (β - 1)

private theorem ode_hasDerivAt {β T : ℝ} {y : ℝ → ℝ} (hT : 0 < T)
    (hy : IsODESol β y T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt y (rhs β (y t)) t := by
  let z (s : ℝ) := y (projIcc 0 T hT.le s)
  have hz : Continuous z :=
    (continuousOn_iff_continuous_domRestrict.mp hy.1).comp continuous_projIcc
  have hz_eq {s : ℝ} (hs : s ∈ Icc 0 T) : z s = y s := by
    simp [z, projIcc_of_mem hT.le hs]
  let H (s : ℝ) := y 0 + ∫ u in (0 : ℝ)..s, rhs β (z u)
  have hc : Continuous (fun u => rhs β (z u)) := (continuous_rhs β).comp hz
  have hH (s : ℝ) : HasDerivAt H (rhs β (z s)) s :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  have heq : EqOn y H (Icc 0 T) :=
    eq_of_has_deriv_right_eq hy.2.2.1 (fun s hs => by
      simpa only [hz_eq ⟨hs.1, hs.2.le⟩, rhs, Pi.sub_apply, id_eq, mul_sub, mul_one]
        using (hH s).hasDerivWithinAt)
      hy.1 (fun s _ => (hH s).continuousAt.continuousWithinAt) (by simp [H])
  rw [← hz_eq ⟨ht.1.le, ht.2.le⟩]
  refine (hH t).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact heq ⟨hs.1.le, hs.2.le⟩

private theorem exp_quad_upper (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (-s) * (s ^ 2 - s - 1) < 1 / 4 := by
  let f (v : ℝ) := Real.exp (-v) * (v ^ 2 - v - 1)
  have hderiv (v : ℝ) : HasDerivAt f (Real.exp (-v) * (v * (3 - v))) v := by
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-v)) v := by
      simpa [id_eq] using ((hasDerivAt_id v).neg).exp
    have hp : HasDerivAt (fun x : ℝ => x ^ 2 - x - 1) (2 * v - 1) v := by
      simpa [id_eq, Pi.sub_apply, Pi.pow_apply] using
        (((hasDerivAt_id v).pow 2).sub (hasDerivAt_id v)).sub_const 1
    have h : HasDerivAt f
        (-Real.exp (-v) * (v ^ 2 - v - 1) + Real.exp (-v) * (2 * v - 1)) v :=
      he.mul hp
    rw [show Real.exp (-v) * (v * (3 - v)) =
      -Real.exp (-v) * (v ^ 2 - v - 1) + Real.exp (-v) * (2 * v - 1) by ring]
    exact h
  have hinc : MonotoneOn f (Icc 0 3) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun v _ => (hderiv v).continuousAt.continuousWithinAt)
      (fun v _ => (hderiv v).hasDerivWithinAt)
    rw [interior_Icc]
    intro v hv
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hv.1.le (sub_nonneg.mpr hv.2.le))
  have hdec : AntitoneOn f (Ici 3) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun v _ => (hderiv v).continuousAt.continuousWithinAt)
      (fun v _ => (hderiv v).hasDerivWithinAt)
    rw [interior_Ici]
    intro v hv
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [show 3 < v from hv])
        (sub_nonpos.mpr hv.le))
  have hf : f s ≤ f 3 := by
    by_cases h : s ≤ 3
    · exact hinc ⟨hs, h⟩ (by norm_num) h
    · have h3 : 3 ≤ s := le_of_not_ge h
      exact hdec (by simp : (3 : ℝ) ∈ Ici 3) (mem_Ici.mpr h3) h3
  have he : (20 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hh := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num : (0 : ℝ) ≤ 2.7182818283)
      (by decide : (3 : ℕ) ≠ 0)
    exact lt_trans (by norm_num) hh
  have hmax : f 3 < 1 / 4 := by
    rw [show f 3 = 5 / Real.exp 3 by dsimp [f]; rw [Real.exp_neg]; ring]
    exact (div_lt_iff₀ (Real.exp_pos 3)).mpr (by linarith only [he])
  exact hf.trans_lt hmax

theorem solution (β : ℝ) (hβ : 5 / 4 < β) (T : ℝ) (hT : T ∈ Ioc 0 1) (y : ℝ → ℝ)
    (hy : IsODESol β y T) :
    (∀ y' : ℝ → ℝ, IsODESol β y' T → EqOn y y' (Icc 0 T)) ∧
      StrictAntiOn y (Icc 0 T) ∧ StrictConvexOn ℝ (Icc 0 T) y ∧
      ∀ t ∈ Ioo 0 T, 0 < iteratedDeriv 3 y t := by
  have hFneg (u : ℝ) (hu : u ∈ Ioc 0 1) : rhs β u < 0 := by
    have hlog := Real.log_nonpos hu.1.le hu.2
    have hp := mul_neg_of_pos_of_neg hu.1 (show Real.log u - 1 < 0 by linarith)
    simp only [rhs, Pi.sub_apply, id_eq]
    linarith
  have hFant : AntitoneOn (rhs β) (Ioc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc ..) (continuous_rhs β).continuousOn
    · intro u hu
      rw [interior_Ioc] at hu
      exact (hasDeriv_rhs β u hu.1).hasDerivWithinAt
    · intro u hu
      rw [interior_Ioc] at hu
      exact Real.log_nonpos hu.1.le hu.2.le
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) := ode_hasDerivAt hT.1 hy ht
  have hneg : StrictAntiOn y (Icc 0 T) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..) hy.1 ?_
    rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    exact hFneg _ (hy.2.2.2 t ⟨ht.1.le, ht.2⟩)
  have hy01 (t : ℝ) (ht : t ∈ Ioo 0 T) : y t ∈ Ioo 0 1 := by
    refine ⟨(hy.2.2.2 t ⟨ht.1.le, ht.2⟩).1, ?_⟩
    rw [← hy.2.1]
    exact hneg ⟨le_rfl, hT.1.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have hsecond (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (deriv y) (Real.log (y t) * rhs β (y t)) t := by
    refine ((hasDeriv_rhs β (y t) (hy01 t ht).1).comp t (hd t ht)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hd s hs).deriv
  refine ⟨?_, hneg, ?_, ?_⟩
  · intro z hz
    let g (t : ℝ) := (y t - z t) ^ 2
    have hg (t : ℝ) (ht : t ∈ Ioo 0 T) :
        HasDerivAt g (2 * (y t - z t) * (rhs β (y t) - rhs β (z t))) t := by
      change HasDerivAt ((y - z) ^ 2) _ t
      simpa [g, mul_assoc, Pi.sub_apply, Pi.pow_apply] using
        ((hd t ht).sub (ode_hasDerivAt hT.1 hz ht)).pow 2
    have ha : AntitoneOn g (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
        (f' := fun t => 2 * (y t - z t) * (rhs β (y t) - rhs β (z t)))
        ((hy.1.sub hz.1).pow 2) ?_ ?_
      · rw [interior_Icc]
        exact fun t ht => (hg t ht).hasDerivWithinAt
      · rw [interior_Icc]
        intro t ht
        have hy' := hy.2.2.2 t ⟨ht.1.le, ht.2⟩
        have hz' := hz.2.2.2 t ⟨ht.1.le, ht.2⟩
        by_cases h : y t ≤ z t
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (sub_nonneg.mpr (hFant hy' hz' h))
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [le_of_not_ge h])
            (sub_nonpos.mpr (hFant hz' hy' (le_of_not_ge h)))
    intro t ht
    have h := ha ⟨le_rfl, hT.1.le⟩ ht ht.1
    dsimp [g] at h
    rw [hy.2.1, hz.2.1] at h
    nlinarith
  · refine strictConvexOn_of_deriv2_pos (convex_Icc ..) hy.1 ?_
    rw [interior_Icc]
    intro t ht
    change 0 < deriv (deriv y) t
    rw [(hsecond t ht).deriv]
    exact mul_pos_of_neg_of_neg (Real.log_neg (hy01 t ht).1 (hy01 t ht).2)
      (hFneg _ (hy.2.2.2 t ⟨ht.1.le, ht.2⟩))
  · intro t ht
    have hp := (hy01 t ht).1
    have hlog := ((Real.hasDerivAt_log hp.ne').comp t (hd t ht))
    have hthird := hlog.mul ((hasDeriv_rhs β (y t) hp).comp t (hd t ht))
    have hlocal : HasDerivAt (iteratedDeriv 2 y)
        ((y t)⁻¹ * rhs β (y t) * rhs β (y t) +
          Real.log (y t) * (Real.log (y t) * rhs β (y t))) t := by
      refine hthird.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [iteratedDeriv_succ, iteratedDeriv_one, (hsecond s hs).deriv] <;> rfl
    rw [iteratedDeriv_succ, hlocal.deriv]
    have hbound := exp_quad_upper (-Real.log (y t)) (by
      linarith [Real.log_nonpos hp.le (hy01 t ht).2.le])
    rw [neg_neg, Real.exp_log hp] at hbound
    have hsign : rhs β (y t) / y t + Real.log (y t) ^ 2 < 0 := by
      have haux : rhs β (y t) + Real.log (y t) ^ 2 * y t < 0 := by
        simp only [rhs, Pi.sub_apply, id_eq]
        nlinarith only [hbound, hβ]
      have hh : rhs β (y t) / y t < -(Real.log (y t) ^ 2) :=
        (div_lt_iff₀ hp).2 (by linarith only [haux])
      linarith only [hh]
    have hprod := mul_pos_of_neg_of_neg
      (hFneg _ (hy.2.2.2 t ⟨ht.1.le, ht.2⟩)) hsign
    rw [show (y t)⁻¹ * rhs β (y t) * rhs β (y t) +
      Real.log (y t) * (Real.log (y t) * rhs β (y t)) =
      rhs β (y t) * (rhs β (y t) / y t + Real.log (y t) ^ 2) by
        rw [div_eq_mul_inv]
        ring]
    exact hprod

