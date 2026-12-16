-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMContinuation.reachablePastM_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:18:27.885693+00:00
-- url     : https://prove2.me/submissions/747f539f-185b-4e49-a4e3-2407902baa1e

import Definitions.hex_7a.hex_6d.Def_Chemotaxis_PDE_Interval_CoupledClassicalRegularity
import Definitions.hex_b6.hex_73.Def_Chemotaxis_PDE_Interval_IntervalResolverLaplacianTransfer
import Definitions.hex_e8.hex_46.Def_Chemotaxis_PDE_Interval_IntervalSemigroupNeumann
import Definitions.hex_f4.hex_e6.Def_Chemotaxis_Paper2_IntervalDomainMBoundedReachability
import Definitions.hex_4b.hex_6b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildClosedSpatial
import Definitions.hex_73.hex_97.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildLogisticTimeDerivative
import Definitions.hex_51.hex_5b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildTimeDerivativeClosed
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_1f.hex_4c.Def_Chemotaxis_Paper2_IntervalDomainPositiveWindowK1OnEndpoint
import Definitions.hex_e7.hex_14.Def_Chemotaxis_Paper2_IntervalMildRegularityFromSpectrum
import Definitions.hex_23.hex_58.Def_Chemotaxis_Paper2_IntervalResolverTimeFromJointUT
import Mathlib
import Theorems.hex_f1.hex_82.Thm_Chemotaxis_MinPersistenceAtoms_elliptic_sup_bound
import Theorems.hex_b0.hex_eb.Thm_Chemotaxis_MinPersistenceAtoms_sliceMin_dini_of_argmin_bound
import Theorems.hex_48.hex_81.Thm_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit_positiveFloorPicardDataM_exists_uniform
import Theorems.hex_fe.hex_ce.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_timeShiftInitialTraceM
import Theorems.hex_82.hex_6d.Thm_Chemotaxis_Paper2_IntervalDomainMMinPersistence_hbdry_left_M_of_chemDiv_limit
import Theorems.hex_db.hex_ee.Thm_Chemotaxis_Paper2_IntervalDomainMMinPersistence_hbdry_right_M_of_chemDiv_limit
import Theorems.hex_2d.hex_d0.Thm_Chemotaxis_Paper2_IntervalDomainMPiecewiseClassical_splice_isClassical
import Theorems.hex_6d.hex_ba.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classicalSolution_overlap_unique
import Theorems.hex_66.hex_55.Thm_Chemotaxis_Paper2_TimeShift_regularityTimeShiftWorks
import Theorems.hex_d9.hex_2d.Thm_Chemotaxis_Paper2_conjugateMildMChemDivJointRep_jointContinuousOn
import Theorems.hex_bb.hex_91.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time
import Theorems.hex_5d.hex_fc.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
import Theorems.hex_7a.hex_b1.Thm_Chemotaxis_Paper2_conjugateMildM_chemHessian_decomposition_after
import Theorems.hex_78.hex_77.Thm_Chemotaxis_Paper2_conjugateMildM_logisticDuhamel_hasDerivAt_time
import Theorems.hex_4a.hex_79.Thm_Chemotaxis_Paper2_conjugateMildM_timeSlice_continuousOn_Ioc
import Theorems.hex_8d.hex_66.Thm_Chemotaxis_Paper2_intervalConjugateDuhamelMapM_initialApproach
import Theorems.hex_4f.hex_60.Thm_Chemotaxis_Paper2_intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem fluxCoeffConst_nonneg {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) :
    0 ≤ fluxCoeffConst β B := by
  unfold fluxCoeffConst; positivity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Flux coefficient bound.**  The flux-divergence coefficient
`g = −β(1+v)^{−β−1}·v_x² + (1+v)^{−β}·v_xx` is bounded by `K₁(β,B) = β(2B)²+2B`
whenever `v ≥ 0`, `|v_x| ≤ 2B`, `|v_xx| ≤ 2B`. -/
theorem flux_coeff_bound
    {β v vx vxx B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hvx : |vx| ≤ 2 * B) (hvxx : |vxx| ≤ 2 * B) :
    |(-β * (1 + v) ^ (-β - 1) * vx ^ 2 + (1 + v) ^ (-β) * vxx)|
      ≤ fluxCoeffConst β B := by
  have h1v : (1 : ℝ) ≤ 1 + v := by linarith
  have h1v_pos : (0 : ℝ) < 1 + v := by linarith
  -- `(1+v)^{−β} ≤ 1`.
  have hφ_le : (1 + v) ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1v (by linarith)
  have hφ_nonneg : 0 ≤ (1 + v) ^ (-β) := Real.rpow_nonneg h1v_pos.le _
  -- `(1+v)^{−β−1} ≤ 1`.
  have hφ1_le : (1 + v) ^ (-β - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1v (by linarith)
  have hφ1_nonneg : 0 ≤ (1 + v) ^ (-β - 1) := Real.rpow_nonneg h1v_pos.le _
  -- `vx² ≤ (2B)²`  and  `|vxx| ≤ 2B`.
  have hvx_sq : vx ^ 2 ≤ (2 * B) ^ 2 := by
    have := abs_le.mp hvx
    nlinarith [sq_nonneg vx, sq_nonneg (2 * B)]
  have hvx_sq_nonneg : 0 ≤ vx ^ 2 := sq_nonneg _
  have h2B_nonneg : 0 ≤ 2 * B := by linarith
  -- Triangle inequality on the two terms.
  calc |(-β * (1 + v) ^ (-β - 1) * vx ^ 2 + (1 + v) ^ (-β) * vxx)|
      ≤ |(-β * (1 + v) ^ (-β - 1) * vx ^ 2)| + |((1 + v) ^ (-β) * vxx)| :=
        abs_add_le _ _
    _ = β * (1 + v) ^ (-β - 1) * vx ^ 2 + (1 + v) ^ (-β) * |vxx| := by
        rw [abs_mul, abs_mul, abs_mul]
        rw [abs_of_nonneg hvx_sq_nonneg, abs_of_nonneg hφ1_nonneg,
          abs_of_nonneg hφ_nonneg, abs_neg, abs_of_nonneg hβ]
    _ ≤ β * 1 * (2 * B) ^ 2 + 1 * (2 * B) := by
        refine add_le_add ?_ ?_
        · refine mul_le_mul ?_ hvx_sq hvx_sq_nonneg (by positivity)
          exact mul_le_mul_of_nonneg_left hφ1_le hβ
        · exact mul_le_mul hφ_le hvxx (abs_nonneg _) (by norm_num)
    _ = fluxCoeffConst β B := by unfold fluxCoeffConst; ring
end Chemotaxis.MinPersistenceAtoms
end
end

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Second-derivative test at a local minimum.**  If `f` is
differentiable near `x`, its derivative has derivative `D` at `x`, and
`x` is a local minimum of `f`, then `0 ≤ D`. -/
theorem deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {x D : ℝ}
    (hmin : IsLocalMin f x)
    (hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf'' : HasDerivAt (deriv f) D x) :
    0 ≤ D := by
  by_contra hD
  push Not at hD
  -- The derivative vanishes at the local minimum.
  have hf'0 : deriv f x = 0 := hmin.deriv_eq_zero
  -- The slope of `deriv f` at `x` tends to `D < 0`; to the right of `x`
  -- this forces `deriv f y < 0`.
  have hslope : Filter.Tendsto (slope (deriv f) x)
      (nhdsWithin x {x}ᶜ) (nhds D) :=
    hasDerivAt_iff_tendsto_slope.mp hf''
  have hev : ∀ᶠ y in nhdsWithin x {x}ᶜ,
      slope (deriv f) x y < D / 2 :=
    hslope.eventually_lt_const (by linarith)
  have hIoi_sub : Set.Ioi x ⊆ ({x}ᶜ : Set ℝ) := fun y hy =>
    Set.mem_compl_singleton_iff.mpr (ne_of_gt hy)
  have hev' : ∀ᶠ y in nhdsWithin x (Set.Ioi x),
      slope (deriv f) x y < D / 2 :=
    hev.filter_mono (nhdsWithin_mono x hIoi_sub)
  have hneg : ∀ᶠ y in nhdsWithin x (Set.Ioi x), deriv f y < 0 := by
    filter_upwards [hev', self_mem_nhdsWithin] with y hy hyI
    have hyx : 0 < y - x := sub_pos.mpr hyI
    have hslope_eq : slope (deriv f) x y = deriv f y / (y - x) := by
      rw [slope_def_field, hf'0]
      ring
    rw [hslope_eq] at hy
    have hD2 : D / 2 < 0 := by linarith
    have := (div_lt_iff₀ hyx).mp (lt_trans hy hD2)
    linarith [this]
  -- Extract concrete radii from the three eventual facts.
  obtain ⟨u, hu_mem, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hboth : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y ∧ f x ≤ f y :=
    hdiff.and hmin
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨ε, hε, hball⟩ := hboth
  set η : ℝ := min ((u - x) / 2) (ε / 2) with hη_def
  have hux : 0 < u - x := sub_pos.mpr hu_mem
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  -- All points of `[x, x+η]` are differentiable and ≥ f x.
  have hIcc_props : ∀ y ∈ Set.Icc x (x + η),
      DifferentiableAt ℝ f y ∧ f x ≤ f y := by
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · have : η ≤ ε / 2 := min_le_right _ _
      linarith [hy.1, hy.2]
    · linarith [hy.1, hy.2, hε]
  -- `deriv f < 0` on the open part.
  have hderiv_neg : ∀ y ∈ Set.Ioo x (x + η), deriv f y < 0 := by
    intro y hy
    apply hu_sub
    have : η ≤ (u - x) / 2 := min_le_left _ _
    exact ⟨hy.1, by linarith [hy.2]⟩
  -- Strict decrease on `[x, x+η]` contradicts the local minimum.
  have hcont : ContinuousOn f (Set.Icc x (x + η)) := fun y hy =>
    ((hIcc_props y hy).1.continuousAt).continuousWithinAt
  have hanti : StrictAntiOn f (Set.Icc x (x + η)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro y hy
    rw [interior_Icc] at hy
    exact hderiv_neg y hy
  have hlt : f (x + η) < f x :=
    hanti (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have hge : f x ≤ f (x + η) :=
    (hIcc_props (x + η) (Set.right_mem_Icc.mpr (by linarith))).2
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem elliptic_deriv_bound
    {w Src : ℝ → ℝ} {μ B Mw : ℝ} (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hMw : 0 ≤ Mw)
    (hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv w) y)
    (hd2c : ContinuousOn (deriv (deriv w)) (Set.Ioo (0 : ℝ) 1))
    (hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv w) y = μ * w y - Src y)
    (hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1, |Src y| ≤ B)
    (hw_bd : ∀ y ∈ Set.Ioo (0 : ℝ) 1, |w y| ≤ Mw)
    (hNeu0 : Filter.Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv w y| ≤ μ * Mw + B := by
  intro y hy
  -- The second derivative is bounded on the interior.
  have hbd2 : ∀ r ∈ Set.Ioo (0:ℝ) 1, |deriv (deriv w) r| ≤ μ * Mw + B := by
    intro r hr
    rw [hPDE r hr]
    calc |μ * w r - Src r| = |μ * w r + -(Src r)| := by ring_nf
      _ ≤ |μ * w r| + |-(Src r)| := abs_add_le _ _
      _ = |μ * w r| + |Src r| := by rw [abs_neg]
      _ ≤ μ * Mw + B := by
          rw [abs_mul, abs_of_nonneg hμ]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hw_bd r hr) hμ) (hSrc r hr)
  -- FTC on `[z, y] ⊂ (0,1)`: `w'(y) − w'(z) = ∫_z^y w''`.
  have hFTC : ∀ z ∈ Set.Ioo (0:ℝ) y,
      |deriv w y - deriv w z| ≤ μ * Mw + B := by
    intro z hz
    have hzy : z < y := hz.2
    have hsub : Set.uIcc z y ⊆ Set.Ioo (0:ℝ) 1 := by
      rw [Set.uIcc_of_le hzy.le]
      intro r hr
      exact ⟨lt_of_lt_of_le hz.1 hr.1, lt_of_le_of_lt hr.2 hy.2⟩
    have hderiv : ∀ r ∈ Set.uIcc z y,
        HasDerivAt (deriv w) (deriv (deriv w) r) r := fun r hr =>
      (hd2 r (hsub hr)).hasDerivAt
    have hint : IntervalIntegrable (deriv (deriv w)) MeasureTheory.volume z y := by
      apply ContinuousOn.intervalIntegrable
      exact hd2c.mono hsub
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [← heq]
    calc |∫ r in z..y, deriv (deriv w) r|
        ≤ (μ * Mw + B) * |y - z| := by
          rw [← Real.norm_eq_abs]
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro r hr
          rw [Set.uIoc_of_le hzy.le] at hr
          rw [Real.norm_eq_abs]
          exact hbd2 r ⟨lt_trans hz.1 hr.1, lt_of_le_of_lt hr.2 hy.2⟩
      _ ≤ (μ * Mw + B) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_pos (sub_pos.mpr hzy)]
          linarith [hz.1, hy.2]
      _ = μ * Mw + B := mul_one _
  -- Send `z → 0⁺` along the Neumann pivot.
  have hclose : ∀ z ∈ Set.Ioo (0:ℝ) y,
      |deriv w y| ≤ μ * Mw + B + |deriv w z| := by
    intro z hz
    calc |deriv w y| = |(deriv w y - deriv w z) + deriv w z| := by ring_nf
      _ ≤ |deriv w y - deriv w z| + |deriv w z| := abs_add_le _ _
      _ ≤ μ * Mw + B + |deriv w z| := by linarith [hFTC z hz]
  have htends : Filter.Tendsto (fun z => μ * Mw + B + |deriv w z|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ * Mw + B + |(0:ℝ)|)) :=
    (tendsto_const_nhds.add (hNeu0.abs))
  have hlim : |deriv w y| ≤ μ * Mw + B + |(0:ℝ)| := by
    apply ge_of_tendsto htends
    filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
    exact hclose z hz
  simpa using hlim
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The spatial minimum is attained and bounds slices from below. -/
theorem sliceMin_isMinOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sInf (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    have := hF (t, x) ⟨ht, hx⟩
    exact (this.comp (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sInf_mem hne
  exact ⟨x, hx, hxeq⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Continuity of the minimum trajectory** on a compact slab. -/
theorem sliceMin_continuousOn {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => sInf (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := by
  -- Uniform continuity on the compact slab.
  have hcpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcpt.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  -- One-sided estimate `m s ≤ m t + ε/2` (and symmetrically).
  have hkey : ∀ r r' : ℝ, r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
      dist r r' < δ →
      sInf (F r '' Set.Icc (0:ℝ) 1)
        ≤ sInf (F r' '' Set.Icc (0:ℝ) 1) + ε / 2 := by
    intro r r' hr hr' hrr'
    obtain ⟨x', hx', hx'eq⟩ := sliceMin_isMinOn hr' hF
    have hbdd : BddBelow (F r '' Set.Icc (0:ℝ) 1) := by
      have hslice : ContinuousOn (F r) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        exact ((hF (r, x) ⟨hr, hx⟩).comp
          (Continuous.continuousWithinAt (by fun_prop))
          (fun y hy => ⟨hr, hy⟩) :
            ContinuousWithinAt (fun y => F r y) _ x)
      exact (isCompact_Icc.image_of_continuousOn hslice).bddBelow
    have hmem : F r x' ∈ F r '' Set.Icc (0:ℝ) 1 :=
      Set.mem_image_of_mem _ hx'
    have h1 : sInf (F r '' Set.Icc (0:ℝ) 1) ≤ F r x' := csInf_le hbdd hmem
    have h2 : dist (F r x') (F r' x') < ε / 2 := by
      have := hmod (r, x') ⟨hr, hx'⟩ (r', x') ⟨hr', hx'⟩ ?_
      · simpa [Function.uncurry] using this
      · rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg]
        exact hrr'
    rw [Real.dist_eq] at h2
    have h3 : F r x' ≤ F r' x' + ε / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    rw [← hx'eq]
    linarith
  have hfwd := hkey s t hs ht hst
  have hbwd := hkey t s ht hs (by rwa [dist_comm])
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Hamilton lower bound.**  `m` continuous on `[a,b]`; for every
`x ∈ [a,b)` and every `r` exceeding `Kₚ·m(x)`, the forward difference
quotient `(m(x) − m(z))/(z − x)` is `< r` arbitrarily close to the
right of `x` (i.e. `m` does not decrease faster than the rate `−Kₚ·m`).
Then `m(a)·e^{−Kₚ(t−a)} ≤ m(t)` on `[a,b]`. -/
theorem hamilton_lower_bound {m : ℝ → ℝ} {a b Kp : ℝ}
    (hcont : ContinuousOn m (Set.Icc a b))
    (hDini : ∀ x ∈ Set.Ico a b, ∀ r : ℝ, Kp * m x < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x), (z - x)⁻¹ * (m x - m z) < r) :
    ∀ x ∈ Set.Icc a b, m a * Real.exp (-Kp * (x - a)) ≤ m x := by
  -- Apply the Grönwall inequality to `f := −m`.
  set f : ℝ → ℝ := fun y => -m y with hf_def
  set f' : ℝ → ℝ := fun y => Kp * m y with hf'_def
  have hf_cont : ContinuousOn f (Set.Icc a b) := hcont.neg
  have hf'_freq : ∀ x ∈ Set.Ico a b, ∀ r, f' x < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x), (z - x)⁻¹ * (f z - f x) < r := by
    intro x hx r hr
    have := hDini x hx r hr
    refine this.mono (fun z hz => ?_)
    have heq : f z - f x = m x - m z := by simp only [hf_def]; ring
    rw [heq]
    exact hz
  have hbound : ∀ x ∈ Set.Ico a b, f' x ≤ (-Kp) * f x + 0 := by
    intro x _hx
    have : f' x = (-Kp) * f x + 0 := by simp only [hf_def, hf'_def]; ring
    exact le_of_eq this
  have hfa : f a ≤ -m a := le_of_eq (by simp [hf_def])
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    hf_cont hf'_freq hfa hbound
  intro x hx
  have hbx := hgron x hx
  rw [gronwallBound_ε0] at hbx
  -- `f x ≤ (−m a)·e^{−Kp(x−a)}`  ⇒  `m a·e^{−Kp(x−a)} ≤ m x`.
  simp only [hf_def] at hbx
  have : m a * Real.exp (-Kp * (x - a)) = -((-m a) * Real.exp (-Kp * (x - a))) := by
    ring
  rw [this]
  linarith [hbx]
end Chemotaxis.MinPersistenceAtoms
end
end

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Min-point PDE estimate retaining positive linear growth.**  Given the
parabolic PDE value at a spatial minimum, the time derivative retains the
whole `a * m` contribution while bounding only chemotaxis and logistic
damping by the supplied ceiling. -/
theorem min_point_estimate_allChi_with_growth
    {χ₀ a b α m M uxx cd G K₁ uT : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hm_nonneg : 0 ≤ m) (hm_le : m ≤ M)
    (huxx : 0 ≤ uxx)
    (hcd : cd = m * G) (hG : |G| ≤ K₁)
    (hpde : uT = uxx - χ₀ * cd + m * (a - b * m ^ α)) :
    (a - (|χ₀| * K₁ + b * M ^ α)) * m ≤ uT := by
  have hM_nonneg : 0 ≤ M := le_trans hm_nonneg hm_le
  have hcd_lb : -(|χ₀| * K₁) * m ≤ -χ₀ * cd := by
    have hterm_abs : |-χ₀ * cd| ≤ |χ₀| * K₁ * m := by
      rw [hcd, abs_mul, abs_neg, abs_mul, abs_of_nonneg hm_nonneg]
      nlinarith [mul_nonneg (abs_nonneg χ₀) hm_nonneg,
        mul_nonneg (abs_nonneg χ₀) (abs_nonneg G)]
    nlinarith [(abs_le.mp hterm_abs).1]
  have hpow_le : m ^ α ≤ M ^ α :=
    Real.rpow_le_rpow hm_nonneg hm_le hα
  have hreact_lb : (a - b * M ^ α) * m ≤ m * (a - b * m ^ α) := by
    have h1 : b * m ^ α ≤ b * M ^ α :=
      mul_le_mul_of_nonneg_left hpow_le hb
    nlinarith [mul_nonneg hm_nonneg (sub_nonneg.mpr h1),
      Real.rpow_nonneg hM_nonneg α]
  rw [hpde]
  have hexpand : (a - (|χ₀| * K₁ + b * M ^ α)) * m =
      -(|χ₀| * K₁) * m + (a - b * M ^ α) * m := by ring
  rw [hexpand]
  linarith [hcd_lb, hreact_lb, huxx]
end Chemotaxis.MinPersistenceAtoms
end
end

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Power-source bound.**  `|ν·u^γ| ≤ ν·M'^γ` for `0 ≤ u ≤ M'`, `0 ≤ γ`,
`0 ≤ ν`. -/
theorem power_source_abs_le
    {ν γ M' u : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hu_nonneg : 0 ≤ u) (hu_le : u ≤ M') :
    |ν * u ^ γ| ≤ ν * M' ^ γ := by
  have hpow_nonneg : 0 ≤ u ^ γ := Real.rpow_nonneg hu_nonneg γ
  have hprod_nonneg : 0 ≤ ν * u ^ γ := mul_nonneg hν hpow_nonneg
  rw [abs_of_nonneg hprod_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_nonneg hu_le hγ) hν
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Elliptic coefficient bounds (the B4 atom).**  A nonnegative interior
solution `w` of the 1-d elliptic identity `w'' = μ w − Src` with `|Src| ≤ B`
and homogeneous Neumann endpoints satisfies `w ≤ B/μ` and the slab-independent
derivative bounds `|w'| ≤ 2B`, `|w''| ≤ 2B` on `(0,1)`. -/
theorem elliptic_coeff_bounds
    {w Src : ℝ → ℝ} {μ B : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B)
    (hcont : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ w y)
    (hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv w) y)
    (hd2c : ContinuousOn (deriv (deriv w)) (Set.Ioo (0 : ℝ) 1))
    (hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv w) y = μ * w y - Src y)
    (hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1, |Src y| ≤ B)
    (hwnn : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w y)
    (hNeu0 : Filter.Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hNeu1 : Filter.Tendsto (deriv w) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    (∀ y ∈ Set.Ioo (0:ℝ) 1, w y ≤ B / μ) ∧
      (∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv w y| ≤ 2 * B) ∧
      (∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv (deriv w) y| ≤ 2 * B) := by
  -- Sup bound `w ≤ B/μ` on the closed interval, restricted to the interior.
  have hsup_Icc := elliptic_sup_bound hμ hcont hd1 hd2 hPDE hSrc hNeu0 hNeu1
  have hsup : ∀ y ∈ Set.Ioo (0:ℝ) 1, w y ≤ B / μ := fun y hy =>
    hsup_Icc y (Set.Ioo_subset_Icc_self hy)
  have hBμ_nonneg : 0 ≤ B / μ := div_nonneg hB hμ.le
  -- `|w| ≤ B/μ` on the interior (using `0 ≤ w`).
  have hw_bd : ∀ y ∈ Set.Ioo (0:ℝ) 1, |w y| ≤ B / μ := by
    intro y hy
    rw [abs_of_nonneg (hwnn y hy)]
    exact hsup y hy
  -- `μ·(B/μ) + B = 2B`.
  have hμcancel : μ * (B / μ) + B = 2 * B := by
    field_simp
    ring
  -- Derivative bound via `elliptic_deriv_bound` with `Mw := B/μ`.
  have hderiv := elliptic_deriv_bound hμ.le hB hBμ_nonneg hd2 hd2c hPDE hSrc
    hw_bd hNeu0
  have hd_bd : ∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv w y| ≤ 2 * B := by
    intro y hy
    have := hderiv y hy
    rwa [hμcancel] at this
  -- Second-derivative bound straight from the identity.
  have hd2_bd : ∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv (deriv w) y| ≤ 2 * B := by
    intro y hy
    rw [hPDE y hy]
    calc |μ * w y - Src y| ≤ |μ * w y| + |Src y| := by
          rw [sub_eq_add_neg]
          exact le_trans (abs_add_le _ _) (by rw [abs_neg])
      _ ≤ μ * (B / μ) + B := by
          refine add_le_add ?_ (hSrc y hy)
          rw [abs_mul, abs_of_pos hμ]
          exact mul_le_mul_of_nonneg_left (hw_bd y hy) hμ.le
      _ = 2 * B := hμcancel
  exact ⟨hsup, hd_bd, hd2_bd⟩
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise continuity in the first variable and a uniform positive-power
Holder modulus in the second variable imply joint continuity on a product set. -/
theorem jointContinuousOn_of_timeSlices_and_uniformHolder
    {f : ℝ → ℝ → ℝ} {I X : Set ℝ} {K theta : ℝ}
    (hK : 0 ≤ K) (htheta : 0 < theta)
    (htime : ∀ x ∈ X, ContinuousOn (fun t ↦ f t x) I)
    (hholder : ∀ t ∈ I, ∀ x ∈ X, ∀ y ∈ X,
      |f t x - f t y| ≤ K * |x - y| ^ theta) :
    ContinuousOn (Function.uncurry f) (I ×ˢ X) := by
  rw [Metric.continuousOn_iff]
  intro q hq eps heps
  obtain ⟨hqI, hqX⟩ := Set.mem_prod.mp hq
  have heps2 : 0 < eps / 2 := by linarith
  have htime_q := htime q.2 hqX
  rw [Metric.continuousOn_iff] at htime_q
  obtain ⟨delta_t, hdelta_t, htime_delta⟩ :=
    htime_q q.1 hqI (eps / 2) heps2
  let modulus : ℝ × ℝ → ℝ :=
    fun z ↦ K * |z.2 - q.2| ^ theta
  have hmodulus_cont : Continuous modulus := by
    dsimp [modulus]
    have habs_cont : Continuous (fun z : ℝ × ℝ ↦ |z.2 - q.2|) := by
      fun_prop
    exact continuous_const.mul
      (habs_cont.rpow_const (fun _ ↦ Or.inr htheta.le))
  have hmodulus_q : modulus q = 0 := by
    simp [modulus, htheta.ne']
  have hmodulus_cont_at : ContinuousAt modulus q :=
    hmodulus_cont.continuousAt
  rw [Metric.continuousAt_iff] at hmodulus_cont_at
  obtain ⟨delta_x, hdelta_x, hmodulus_delta⟩ :=
    hmodulus_cont_at (eps / 2) heps2
  refine ⟨min delta_t delta_x, lt_min hdelta_t hdelta_x, ?_⟩
  intro z hz hzdist
  obtain ⟨hzI, hzX⟩ := Set.mem_prod.mp hz
  have hzdist_t : dist z.1 q.1 < delta_t := by
    calc
      dist z.1 q.1 ≤ dist z q := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      _ < delta_t := lt_of_lt_of_le hzdist (min_le_left _ _)
  have hzdist_x : dist z q < delta_x :=
    lt_of_lt_of_le hzdist (min_le_right _ _)
  have htime_close := htime_delta z.1 hzI hzdist_t
  have hmodulus_close := hmodulus_delta hzdist_x
  have hmodulus_nonneg : 0 ≤ modulus z :=
    mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _)
  have hspace_close : K * |z.2 - q.2| ^ theta < eps / 2 := by
    rw [hmodulus_q, Real.dist_eq, sub_zero,
      abs_of_nonneg hmodulus_nonneg] at hmodulus_close
    exact hmodulus_close
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
  calc
    |f z.1 z.2 - f q.1 q.2|
        ≤ |f z.1 z.2 - f z.1 q.2| +
            |f z.1 q.2 - f q.1 q.2| :=
          abs_sub_le _ _ _
    _ < eps / 2 + eps / 2 := by
      apply add_lt_add_of_le_of_lt
      · exact (hholder z.1 hzI z.2 hzX q.2 hqX).trans
          hspace_close.le
      · simpa [Real.dist_eq] using htime_close
    _ = eps := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A Holder modulus uniform on every positive-time strip is enough for joint
continuity on the open positive-time slab.  The modulus may deteriorate as the
lower time cutoff tends to zero. -/
theorem jointContinuousOn_Ioo_of_timeSlices_and_positiveStripHolder
    {f : ℝ → ℝ → ℝ} {T : ℝ} {X : Set ℝ} {theta : ℝ}
    (htheta : 0 < theta)
    (htime : ∀ x ∈ X,
      ContinuousOn (fun t ↦ f t x) (Set.Ioo (0 : ℝ) T))
    (hholder : ∀ tau : ℝ, 0 < tau →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc tau T, ∀ x ∈ X, ∀ y ∈ X,
        |f t x - f t y| ≤ K * |x - y| ^ theta) :
    ContinuousOn (Function.uncurry f)
      (Set.Ioo (0 : ℝ) T ×ˢ X) := by
  intro q hq
  obtain ⟨hq_time, hqX⟩ := Set.mem_prod.mp hq
  let tau : ℝ := q.1 / 2
  have htau_pos : 0 < tau := by
    dsimp [tau]
    linarith [hq_time.1]
  have htau_q : tau < q.1 := by
    dsimp [tau]
    linarith [hq_time.1]
  obtain ⟨K, hK, hKholder⟩ := hholder tau htau_pos
  have htime_local : ∀ x ∈ X,
      ContinuousOn (fun t ↦ f t x) (Set.Ioo tau T) := by
    intro x hx
    exact (htime x hx).mono (by
      intro t ht
      exact ⟨htau_pos.trans ht.1, ht.2⟩)
  have hholder_local : ∀ t ∈ Set.Ioo tau T, ∀ x ∈ X, ∀ y ∈ X,
      |f t x - f t y| ≤ K * |x - y| ^ theta := by
    intro t ht x hx y hy
    exact hKholder t ⟨ht.1.le, ht.2.le⟩ x hx y hy
  have hjoint_local :=
    jointContinuousOn_of_timeSlices_and_uniformHolder
      hK htheta htime_local hholder_local
  have hq_local : q ∈ Set.Ioo tau T ×ˢ X :=
    Set.mem_prod.mpr ⟨⟨htau_q, hq_time.2⟩, hqX⟩
  apply (hjoint_local q hq_local).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Set.Ioi tau ×ˢ Set.univ,
    prod_mem_nhds (Ioi_mem_nhds htau_q) Filter.univ_mem, ?_⟩
  intro z hz
  obtain ⟨hz_open, hz_global⟩ := hz
  obtain ⟨hz_tau, _hz_univ⟩ := Set.mem_prod.mp hz_open
  obtain ⟨hz_time, hzX⟩ := Set.mem_prod.mp hz_global
  exact Set.mem_prod.mpr ⟨⟨hz_tau, hz_time.2⟩, hzX⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PaperPositiveInitialDatum.admissible
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    D.initialAdmissible u₀ :=
  h.1
end
end Chemotaxis.Paper2
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Hamilton lower bound for the spatial minimum.**  Under the min-point
bound `hbound`, the minimum trajectory decays no faster than `e^{−Kp·t}`. -/
theorem sliceMin_hamilton_bound
    {F : ℝ → ℝ → ℝ} {a b Kp : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => F r y) (Set.Icc a b))
    (hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r => F r y) (deriv (fun r => F r y) s) s)
    (hm_cont : ContinuousOn (fun t => sInf (F t '' Set.Icc (0 : ℝ) 1))
      (Set.Icc a b))
    (hdF_cont : ContinuousOn
      (Function.uncurry (fun s y => deriv (fun r => F r y) s))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hbound : ∀ s ∈ Set.Icc a b, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      F s xs = sInf (F s '' Set.Icc (0 : ℝ) 1) →
      -Kp * sInf (F s '' Set.Icc (0 : ℝ) 1) ≤ deriv (fun r => F r xs) s) :
    ∀ t ∈ Set.Icc a b,
      sInf (F a '' Set.Icc (0:ℝ) 1) * Real.exp (-Kp * (t - a))
        ≤ sInf (F t '' Set.Icc (0:ℝ) 1) :=
  hamilton_lower_bound hm_cont
    (sliceMin_dini_of_argmin_bound hF hslice_cont hslice_diff hm_cont
      hdF_cont hbound)
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.IntervalDomain Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The zero-extension lift attains a local minimum (over `ℝ`) at an interior
spatial argmin. -/
theorem intervalDomainLift_isLocalMin_of_argmin
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmin : ∀ y, u x ≤ u y) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMin (intervalDomainLift u) x.1 := by
  -- `x.1 ∈ Icc`, so `lift u x.1 = u x`.
  have hxIcc : x.1 ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hint
  have hlift_x : intervalDomainLift u x.1 = u x := by
    rw [intervalDomainLift, dif_pos hxIcc]
  -- On the open interior `(0,1) ∈ 𝓝 x.1`, the lift dominates its value at `x.1`.
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo.mem_nhds hint, fun y hy => ?_⟩
  have hyIcc : y ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hy
  rw [hlift_x, intervalDomainLift, dif_pos hyIcc]
  exact hmin ⟨y, hyIcc⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Vanishing spatial derivative at an interior argmin.** -/
theorem interior_argmin_deriv_zero
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmin : ∀ y, u x ≤ u y) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (intervalDomainLift u) x.1) :
    HasDerivAt (intervalDomainLift u) 0 x.1 := by
  have hlm := intervalDomainLift_isLocalMin_of_argmin hmin hint
  have hz : deriv (intervalDomainLift u) x.1 = 0 := hlm.deriv_eq_zero
  have := hdiff.hasDerivAt
  rwa [hz] at this
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful general-`m` chemotaxis divergence at a positive spatial
critical point. -/
theorem chemDivM_at_critical
    {p : CM2Params} {u v : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    {vx vxx : ℝ}
    (hu_pos : 0 < intervalDomainLift u x.1)
    (hux : HasDerivAt (intervalDomainLift u) 0 x.1)
    (hv : HasDerivAt (intervalDomainLift v) vx x.1)
    (hvxx : HasDerivAt (deriv (intervalDomainLift v)) vxx x.1)
    (hvnn : ∀ y, 0 ≤ intervalDomainLift v y) :
    intervalDomainChemotaxisDivM p u v x =
      intervalDomainLift u x.1 ^ p.m *
        (-p.β * (1 + intervalDomainLift v x.1) ^ (-p.β - 1) * vx ^ 2
          + (1 + intervalDomainLift v x.1) ^ (-p.β) * vxx) := by
  set V : ℝ → ℝ := intervalDomainLift v with hV_def
  set U : ℝ → ℝ := intervalDomainLift u with hU_def
  have hpos : ∀ y, (0 : ℝ) < 1 + V y := fun y => by
    have := hvnn y
    rw [hV_def]
    linarith
  have hPeq : (fun y => deriv V y / (1 + V y) ^ p.β) =
      (fun y => deriv V y * (1 + V y) ^ (-p.β)) := by
    funext y
    rw [Real.rpow_neg (le_of_lt (hpos y)), div_eq_mul_inv]
  have hP : HasDerivAt (fun y => deriv V y / (1 + V y) ^ p.β)
      (-p.β * (1 + V x.1) ^ (-p.β - 1) * vx ^ 2
        + (1 + V x.1) ^ (-p.β) * vxx) x.1 := by
    rw [hPeq]
    exact Chemotaxis.MinPersistenceAtoms.flux_integrand_hasDerivAt
      hv hvxx (hpos x.1)
  have hUpow : HasDerivAt (fun y => U y ^ p.m) 0 x.1 := by
    have hchain := hux.rpow_const (p := p.m)
      (Or.inl (ne_of_gt hu_pos))
    convert hchain using 1; ring
  have hFeq :
      (fun y => U y ^ p.m * deriv V y / (1 + V y) ^ p.β) =
        (fun y => U y ^ p.m * (deriv V y / (1 + V y) ^ p.β)) := by
    funext y
    rw [mul_div_assoc]
  have hmul : HasDerivAt
      (fun y => U y ^ p.m * (deriv V y / (1 + V y) ^ p.β))
      (0 * (deriv V x.1 / (1 + V x.1) ^ p.β) +
        U x.1 ^ p.m *
          (-p.β * (1 + V x.1) ^ (-p.β - 1) * vx ^ 2
            + (1 + V x.1) ^ (-p.β) * vxx)) x.1 := by
    have hsimpa := hUpow.mul hP
    exact hsimpa
  rw [intervalDomainChemotaxisDivM, ← hU_def, ← hV_def, hFeq, hmul.deriv]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Extract one factor of a positive base from a real power. -/
theorem rpow_eq_rpow_sub_one_mul
    {z q : ℝ} (hz : 0 < z) :
    z ^ q = z ^ (q - 1) * z := by
  calc
    z ^ q = z ^ ((q - 1) + 1) := by ring_nf
    _ = z ^ (q - 1) * z ^ (1 : ℝ) := Real.rpow_add hz _ _
    _ = z ^ (q - 1) * z := by rw [Real.rpow_one]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Interior critical-point Hamilton estimate for the faithful general-`m`
flux, retaining the positive linear reaction. -/
theorem min_point_estimate_interior_M_allChi_with_growth
    {p : CM2Params} {u v : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    {vx vxx M uT : ℝ}
    (hm : 1 ≤ p.m)
    (hux : HasDerivAt (intervalDomainLift u) 0 x.1)
    (hv : HasDerivAt (intervalDomainLift v) vx x.1)
    (hvxx : HasDerivAt (deriv (intervalDomainLift v)) vxx x.1)
    (hvnn : ∀ y, 0 ≤ intervalDomainLift v y)
    (hM : 0 ≤ M)
    (hvx_bd : |vx| ≤ 2 * (p.ν * M ^ p.γ))
    (hvxx_bd : |vxx| ≤ 2 * (p.ν * M ^ p.γ))
    (hu_pos : 0 < intervalDomainLift u x.1)
    (hu_le : intervalDomainLift u x.1 ≤ M)
    (huxx : 0 ≤ deriv (deriv (intervalDomainLift u)) x.1)
    (hpde : uT = deriv (deriv (intervalDomainLift u)) x.1
        - p.χ₀ * intervalDomainChemotaxisDivM p u v x
        + intervalDomainLift u x.1 *
            (p.a - p.b * intervalDomainLift u x.1 ^ p.α)) :
    generalMMinGrowthRate p M * intervalDomainLift u x.1 ≤ uT := by
  let U : ℝ := intervalDomainLift u x.1
  let B : ℝ := p.ν * M ^ p.γ
  let K : ℝ := Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β B
  let G : ℝ :=
    -p.β * (1 + intervalDomainLift v x.1) ^ (-p.β - 1) * vx ^ 2
      + (1 + intervalDomainLift v x.1) ^ (-p.β) * vxx
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg p.hν.le (Real.rpow_nonneg hM _)
  have hG : |G| ≤ K := by
    exact Chemotaxis.MinPersistenceAtoms.flux_coeff_bound
      p.hβ hB (hvnn x.1) hvx_bd hvxx_bd
  have hpow_le : U ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
    Real.rpow_le_rpow hu_pos.le hu_le (by linarith)
  have hpow_nonneg : 0 ≤ U ^ (p.m - 1) :=
    Real.rpow_nonneg hu_pos.le _
  have hG' : |U ^ (p.m - 1) * G| ≤ M ^ (p.m - 1) * K := by
    rw [abs_mul, abs_of_nonneg hpow_nonneg]
    exact mul_le_mul hpow_le hG (abs_nonneg _) (Real.rpow_nonneg hM _)
  have hcd0 := chemDivM_at_critical (p := p) hu_pos hux hv hvxx hvnn
  have hcd : intervalDomainChemotaxisDivM p u v x =
      U * (U ^ (p.m - 1) * G) := by
    rw [hcd0]
    dsimp [U, G]
    rw [rpow_eq_rpow_sub_one_mul hu_pos]
    ring
  have hmain := Chemotaxis.MinPersistenceAtoms.min_point_estimate_allChi_with_growth
    p.hb p.hα.le hu_pos.le hu_le huxx hcd hG' hpde
  simpa [generalMMinGrowthRate, generalMMinSlopeConst, U, B, K] using hmain
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Chemical v-slice coefficient bounds.**  From the `C²` / elliptic-identity
/ Neumann / nonnegativity facts of a classical chemical slice `v` (source
`ν·u^γ`, `0 ≤ u ≤ M'`), the resolver derivative bounds `|v_x|, |v_xx| ≤ 2νM'^γ`
on the open interior. -/
theorem v_slice_coeff_bounds
    {p : CM2Params} {u v : intervalDomainPoint → ℝ} {M' : ℝ}
    (hM' : 0 ≤ M')
    (hv_c2 : ContDiffOn ℝ 2 (intervalDomainLift v) (Set.Ioo (0 : ℝ) 1))
    (hv_cont : ContinuousOn (intervalDomainLift v) (Set.Icc (0 : ℝ) 1))
    (hv_nonneg : ∀ y, 0 ≤ intervalDomainLift v y)
    (hu_nonneg : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ intervalDomainLift u y)
    (hu_le : ∀ y ∈ Set.Ioo (0 : ℝ) 1, intervalDomainLift u y ≤ M')
    (hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv (intervalDomainLift v)) y
        = p.μ * intervalDomainLift v y - p.ν * (intervalDomainLift u y) ^ p.γ)
    (hNeu0 : Tendsto (deriv (intervalDomainLift v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hNeu1 : Tendsto (deriv (intervalDomainLift v)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    (∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv (intervalDomainLift v) y| ≤ 2 * (p.ν * M' ^ p.γ)) ∧
      (∀ y ∈ Set.Ioo (0:ℝ) 1,
        |deriv (deriv (intervalDomainLift v)) y| ≤ 2 * (p.ν * M' ^ p.γ)) := by
  set B : ℝ := p.ν * M' ^ p.γ with hB_def
  have hB_nonneg : 0 ≤ B := by
    rw [hB_def]; exact mul_nonneg p.hν.le (Real.rpow_nonneg hM' _)
  -- Differentiability data from `C²`.
  have hd1 : ∀ y ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (intervalDomainLift v) y :=
    fun y hy => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hy).1.differentiableAt
  have hd2 : ∀ y ∈ Set.Ioo (0:ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift v)) y :=
    fun y hy => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hy).2.differentiableAt
  have hdv1 : ContDiffOn ℝ 1 (deriv (intervalDomainLift v)) (Set.Ioo (0:ℝ) 1) :=
    hv_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdv0 : ContDiffOn ℝ 0 (deriv (deriv (intervalDomainLift v))) (Set.Ioo (0:ℝ) 1) :=
    hdv1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2c : ContinuousOn (deriv (deriv (intervalDomainLift v))) (Set.Ioo (0:ℝ) 1) :=
    hdv0.continuousOn
  -- Source bound `|ν·u^γ| ≤ B`.
  have hSrc : ∀ y ∈ Set.Ioo (0:ℝ) 1,
      |p.ν * (intervalDomainLift u y) ^ p.γ| ≤ B :=
    fun y hy => power_source_abs_le p.hν.le p.hγ.le (hu_nonneg y hy) (hu_le y hy)
  -- Apply the B4 atom.
  have hbounds := elliptic_coeff_bounds (w := intervalDomainLift v)
    (Src := fun y => p.ν * (intervalDomainLift u y) ^ p.γ) (μ := p.μ) (B := B)
    p.hμ hB_nonneg hv_cont hd1 hd2 hd2c hPDE hSrc (fun y _ => hv_nonneg y) hNeu0 hNeu1
  exact ⟨hbounds.2.1, hbounds.2.2⟩
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.IntervalDomain Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Nonnegative second derivative at an interior argmin.**  If `x*` is a
spatial argmin of `u` in the open interior and the lift is `C²` there, then
`0 ≤ (lift u)''(x*)`. -/
theorem interior_argmin_deriv2_nonneg
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmin : ∀ y, u x ≤ u y) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Ioo (0 : ℝ) 1)) :
    0 ≤ deriv (deriv (intervalDomainLift u)) x.1 := by
  have hlm := intervalDomainLift_isLocalMin_of_argmin hmin hint
  have hdiff_ev : ∀ᶠ y in nhds x.1, DifferentiableAt ℝ (intervalDomainLift u) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hint] with y hy
    exact (hu_c2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)
  have hf'' := (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hint).2
  exact deriv2_nonneg_of_isLocalMin hlm hdiff_ev hf''
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.IntervalDomain Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Per-solution minimum persistence.**  Under the regularity facts and the
min-point bound, every pointwise value stays above the Hamilton lower bound. -/
theorem solution_minPersist_core
    {u : ℝ → intervalDomainPoint → ℝ} {a b Kp : ℝ}
    (hF : ContinuousOn
      (Function.uncurry (fun t y => intervalDomainLift (u t) y))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => intervalDomainLift (u r) y) (Set.Icc a b))
    (hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r => intervalDomainLift (u r) y)
        (deriv (fun r => intervalDomainLift (u r) y) s) s)
    (hdF_cont : ContinuousOn
      (Function.uncurry
        (fun s y => deriv (fun r => intervalDomainLift (u r) y) s))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hbound : ∀ s ∈ Set.Icc a b, ∀ ys ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u s) ys
          = sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
        -Kp * sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1)
          ≤ deriv (fun r => intervalDomainLift (u r) ys) s) :
    ∀ t ∈ Set.Icc a b, ∀ x : intervalDomainPoint,
      sInf (intervalDomainLift (u a) '' Set.Icc (0:ℝ) 1)
          * Real.exp (-Kp * (t - a))
        ≤ u t x := by
  set F : ℝ → ℝ → ℝ := fun t y => intervalDomainLift (u t) y with hF_def
  have hm_cont : ContinuousOn (fun t => sInf (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := sliceMin_continuousOn hF
  -- Hamilton lower bound on the minimum trajectory.
  have hham := sliceMin_hamilton_bound hF hslice_cont hslice_diff hm_cont
    hdF_cont hbound
  intro t ht x
  -- `u t x = F t x.1 ≥ m_u(t)` (pointwise ≥ minimum).
  have hxIcc : (x.1 : ℝ) ∈ Set.Icc (0:ℝ) 1 := x.2
  have hux : F t x.1 = u t x := by
    simp only [hF_def, intervalDomainLift, dif_pos hxIcc]
  -- `sInf (F t '' [0,1]) ≤ F t x.1` (bdd below via compact image).
  have hslice_t : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro y hy
    have := hF (t, y) ⟨ht, hy⟩
    exact (this.comp (Continuous.continuousWithinAt (by fun_prop))
      (fun w hw => ⟨ht, hw⟩) : ContinuousWithinAt (fun w => F t w) _ y)
  have hbdd : BddBelow (F t '' Set.Icc (0:ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hslice_t).bddBelow
  have hmin_le : sInf (F t '' Set.Icc (0:ℝ) 1) ≤ F t x.1 :=
    csInf_le hbdd (Set.mem_image_of_mem _ hxIcc)
  -- Chain: `m_u(a)·e^{…} ≤ m_u(t) ≤ F t x.1 = u t x`.
  calc sInf (intervalDomainLift (u a) '' Set.Icc (0:ℝ) 1)
        * Real.exp (-Kp * (t - a))
      ≤ sInf (F t '' Set.Icc (0:ℝ) 1) := hham t ht
    _ ≤ F t x.1 := hmin_le
    _ = u t x := hux
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem lift_eq_interior_from_ad8b1d8424 (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Interior minimum estimate projected from a faithful general-`m` classical
solution, retaining its positive linear growth. -/
theorem interior_min_point_of_solution_M_allChi_with_growth
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint} {M : ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : ∀ y, u t x ≤ u t y)
    (hM : 0 ≤ M)
    (hu_bd : ∀ y, |intervalDomainLift (u t) y| ≤ M) :
    generalMMinGrowthRate p M * u t x ≤ intervalDomain.timeDeriv u t x := by
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨h3, _, _, h6, h7, _, _⟩ := hsol.regularity
  have hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Ioo (0 : ℝ) 1) := (h3 t htmem).1
  have hv_c2 : ContDiffOn ℝ 2 (intervalDomainLift (v t))
      (Set.Ioo (0 : ℝ) 1) := (h3 t htmem).2
  have hv_cont : ContinuousOn (intervalDomainLift (v t))
      (Set.Icc (0 : ℝ) 1) := (h7 t htmem).2.1.continuousOn
  have hNeu0 : Tendsto (deriv (intervalDomainLift (v t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := (h6 t htmem).2.1
  have hNeu1 : Tendsto (deriv (intervalDomainLift (v t)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := (h6 t htmem).2.2
  have hu_pos : ∀ y, 0 < u t y := fun y => hsol.u_pos_prime ht0 htT
  have hv_nn : ∀ y, 0 ≤ intervalDomainLift (v t) y := by
    intro y
    unfold intervalDomainLift
    split_ifs
    · exact hsol.v_nonneg ht0 htT
    · exact le_rfl
  have hu_nonneg_int : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ intervalDomainLift (u t) y := by
    intro y hy
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_ad8b1d8424 (u t) hy]
    exact (hu_pos _).le
  have hu_le_int : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ M :=
    fun y _ => (le_abs_self _).trans (hu_bd y)
  have hPDE_v : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y =
        p.μ * intervalDomainLift (v t) y -
          p.ν * intervalDomainLift (u t) y ^ p.γ := by
    intro y hy
    have hxy : (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈
        intervalDomainM.inside := hy
    have hpv := hsol.pde_v ht0 htT hxy
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_ad8b1d8424 (v t) hy, _root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_ad8b1d8424 (u t) hy]
    have hlap : intervalDomainM.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) =
          deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  have hvb := Chemotaxis.MinPersistenceAtoms.v_slice_coeff_bounds
    (p := p) (u := u t) (v := v t) (M' := M)
    hM hv_c2 hv_cont hv_nn hu_nonneg_int hu_le_int hPDE_v hNeu0 hNeu1
  have hux := Chemotaxis.MinPersistenceAtoms.interior_argmin_deriv_zero
    hmin hint
      ((Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
        isOpen_Ioo hu_c2 hint).1.differentiableAt)
  have hvpair := Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
    isOpen_Ioo hv_c2 hint
  have huxx := Chemotaxis.MinPersistenceAtoms.interior_argmin_deriv2_nonneg
    hmin hint hu_c2
  have hux_lift : intervalDomainLift (u t) x.1 = u t x := by
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_ad8b1d8424 (u t) hint]
  have hpde := hsol.pde_u ht0 htT hint
  have hpde' : intervalDomain.timeDeriv u t x =
      deriv (deriv (intervalDomainLift (u t))) x.1 -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
        intervalDomainLift (u t) x.1 *
          (p.a - p.b * intervalDomainLift (u t) x.1 ^ p.α) := by
    rw [hux_lift]
    exact hpde
  have hmain := min_point_estimate_interior_M_allChi_with_growth
    (p := p) (u := u t) (v := v t) (x := x)
    (M := M) (uT := intervalDomain.timeDeriv u t x)
    hm hux hvpair.1 hvpair.2 hv_nn hM
    (hvb.1 x.1 hint) (hvb.2 x.1 hint)
    (by simpa [hux_lift] using hu_pos x) (hu_le_int x.1 hint)
    huxx hpde'
  rwa [hux_lift] at hmain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Interior minimum estimate in the exact Hamilton-bound shape. -/
theorem hbound_interior_M_allChi_with_growth
    {p : CM2Params} {T s M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs0 : 0 < s) (hsT : s < T) (hM : 0 ≤ M)
    (hu_bd : ∀ y, |intervalDomainLift (u s) y| ≤ M)
    {ys : ℝ} (hys_int : ys ∈ Set.Ioo (0 : ℝ) 1)
    (hargmin : intervalDomainLift (u s) ys =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1)) :
    generalMMinGrowthRate p M *
        sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
      deriv (fun r => intervalDomainLift (u r) ys) s := by
  let x : intervalDomainPoint := ⟨ys, Set.Ioo_subset_Icc_self hys_int⟩
  have hlift_x : intervalDomainLift (u s) ys = u s x := by
    rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hys_int)]
  have husx_eq : u s x =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) := by
    rw [← hlift_x]
    exact hargmin
  have hslice_cont : ContinuousOn (intervalDomainLift (u s))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 s ⟨hs0, hsT⟩).1.1.continuousOn
  have hbdd : BddBelow
      (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hslice_cont).bddBelow
  have hmin : ∀ z : intervalDomainPoint, u s x ≤ u s z := by
    intro z
    have hz_lift : intervalDomainLift (u s) z.1 = u s z := by
      simp only [intervalDomainLift]
      exact dif_pos z.2
    rw [husx_eq, ← hz_lift]
    exact csInf_le hbdd (Set.mem_image_of_mem _ z.2)
  have hmp := interior_min_point_of_solution_M_allChi_with_growth
    hm hsol hs0 hsT hys_int hmin hM hu_bd
  have htd_eq : intervalDomain.timeDeriv u s x =
      deriv (fun r => intervalDomainLift (u r) ys) s := by
    have hfun : (fun r => u r x) =
        (fun r => intervalDomainLift (u r) ys) := by
      funext r
      rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hys_int)]
    change deriv (fun r => u r x) s = _
    rw [hfun]
  rw [htd_eq, husx_eq] at hmp
  exact hmp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Historical interior Hamilton bound with the nonnegative linear reaction
discarded. -/
theorem hbound_interior_M_allChi
    {p : CM2Params} {T s M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs0 : 0 < s) (hsT : s < T) (hM : 0 ≤ M)
    (hu_bd : ∀ y, |intervalDomainLift (u s) y| ≤ M)
    {ys : ℝ} (hys_int : ys ∈ Set.Ioo (0 : ℝ) 1)
    (hargmin : intervalDomainLift (u s) ys =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1)) :
    -generalMMinSlopeConst p M *
        sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
      deriv (fun r => intervalDomainLift (u r) ys) s := by
  have hgrowth := hbound_interior_M_allChi_with_growth hm hsol hs0 hsT hM
    hu_bd hys_int hargmin
  have hmin_nonneg : 0 ≤
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) := by
    rw [← hargmin]
    have hysIcc : ys ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hys_int
    simpa [intervalDomainLift, hysIcc] using
      (hsol.u_pos_prime
        (x := (⟨ys, hysIcc⟩ : intervalDomainPoint)) hs0 hsT).le
  unfold generalMMinGrowthRate at hgrowth
  nlinarith [mul_nonneg p.ha hmin_nonneg]
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverLaplacianTransfer
noncomputable section
open Chemotaxis.Paper2 Chemotaxis.PDE Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper2 (liftRepr clamp01 clamp01_continuous clamp01_mem clamp01_eq_self liftRepr_eq_on_Icc
  liftRepr_continuous cosineCoeffs_congr_on_Icc cosineCoeffs_liftRepr
  fourierCoeff_reflCircle_summable_of_repr solution_lift_pos source_contDiffOn_Icc
  source_deriv_endpoint_eq_zero source_deriv_tendsto_endpoint
  sourceCoeffQuadraticDecay_of_solution rpow_lipschitz_on_Icc_zeroM_of_one_le_gamma)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalCosineInversion (intervalCosine_hasSum_pointwise intervalCosineCoeff_summable_abs reflCircle)
open Chemotaxis.HeatKernelGradientEstimates (unitIntervalNeumannCosineCoeff)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Pointwise identity `deriv (resolverGradReal p u) y = intervalNeumannResolverRLap p u ⟨y,hy⟩`**
on `Icc 0 1`, under `SourceCoeffQuadraticDecay`.  Direct corollary of
`resolverGradReal_hasDerivAt_RLap`. -/
theorem deriv_resolverGradReal_eq_RLap
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => resolverGradReal p u z) y =
      intervalNeumannResolverRLap p u ⟨y, hy⟩ :=
  (resolverGradReal_hasDerivAt_RLap hdecay hy).deriv
end
end Chemotaxis.IntervalResolverLaplacianTransfer
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Closed-interval bound for the elliptic reaction coefficient. -/
theorem vReactionM_abs_le_Icc
    {p : CM2Params} {T t M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u t x ≤ M) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p.μ * intervalDomainLift (v t) y -
        p.ν * intervalDomainLift (u t) y ^ p.γ| ≤
          2 * (p.ν * M ^ p.γ) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨h3, _, _, h6, h7, _, _⟩ := hsol.regularity
  have hU2c := (h7 t ht).1.1
  have hV2c := (h7 t ht).2.1
  have hUcont := hU2c.continuousOn
  have hVcont := hV2c.continuousOn
  have hVnn : ∀ y, 0 ≤ intervalDomainLift (v t) y := by
    intro y
    unfold intervalDomainLift
    split_ifs
    · exact hsol.v_nonneg ht0 htT
    · exact le_rfl
  have hUnn : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ intervalDomainLift (u t) y := by
    intro y hy
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (u t) hy]
    exact (hsol.u_pos_prime ht0 htT).le
  have hUle : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ M := by
    intro y hy
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (u t) hy]
    exact hu_le _
  have hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y =
        p.μ * intervalDomainLift (v t) y -
          p.ν * intervalDomainLift (u t) y ^ p.γ := by
    intro y hy
    have hpv := hsol.pde_v ht0 htT
      (show (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈
        intervalDomainM.inside from hy)
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (v t) hy, _root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (u t) hy]
    have hlap : intervalDomainM.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) =
          deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  have hvb := Chemotaxis.MinPersistenceAtoms.v_slice_coeff_bounds
    (p := p) (u := u t) (v := v t) (M' := M)
    hM (h3 t ht).2 hVcont hVnn hUnn hUle hPDE
      (h6 t ht).2.1 (h6 t ht).2.2
  let F : ℝ → ℝ := fun y =>
    p.μ * intervalDomainLift (v t) y -
      p.ν * intervalDomainLift (u t) y ^ p.γ
  have hUpos : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 < intervalDomainLift (u t) y := by
    intro y hy
    simpa [intervalDomainLift, hy] using
      hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomainPoint)) ht0 htT
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    exact (continuousOn_const.mul hVcont).sub
      (continuousOn_const.mul
        (hUcont.rpow_const (fun y hy => Or.inl (hUpos y hy).ne')))
  have hclosure : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
    closure_Ioo (by norm_num)
  intro y hy
  apply le_on_closure (s := Set.Ioo (0 : ℝ) 1)
    (f := fun z => |F z|)
    (g := fun _ => 2 * (p.ν * M ^ p.γ))
  · intro z hz
    simpa [F, hPDE z hz] using hvb.2 z hz
  · simpa [hclosure] using hFcont.abs
  · exact continuousOn_const
  · simpa [hclosure] using hy
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem boundaryChemDivMReal_eq_physicalRep_eventually
    {p : CM2Params} {T t e : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    (fun y => boundaryChemDivMReal p (u t) (v t) y) =ᶠ[
      nhdsWithin e (Set.Ioo (0 : ℝ) 1)]
        (classicalChemDivMPhysicalRep p u v t) := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [boundaryChemDivMReal, dif_pos (Set.Ioo_subset_Icc_self hy)]
  exact intervalDomainMChemotaxisDiv_eq_physicalRep_interior
    hsol ht0 htT hy
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Left endpoint factor/bound and one-sided physical divergence limit. -/
theorem boundaryChemDivM_left_limit_factor
    {p : CM2Params} {T t M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u t x ≤ M) :
    ∃ g : ℝ,
      |g| ≤ M ^ (p.m - 1) *
        Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β (p.ν * M ^ p.γ) ∧
      Tendsto (boundaryChemDivMReal p (u t) (v t))
        (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1))
        (nhds (intervalDomainLift (u t) 0 * g)) := by
  let U0 := intervalDomainLift (u t) 0
  let V0 := intervalDomainLift (v t) 0
  let r := p.μ * V0 - p.ν * U0 ^ p.γ
  let G := -p.β * (1 + V0) ^ (-p.β - 1) * (0 : ℝ) ^ 2 +
    (1 + V0) ^ (-p.β) * r
  let g := U0 ^ (p.m - 1) * G
  refine ⟨g, ?_, ?_⟩
  · have hU0 : 0 < U0 := by
      dsimp [U0]
      have hsimpa := hsol.u_pos_prime (x := (⟨0, ⟨le_rfl, zero_le_one⟩⟩ :
          intervalDomainPoint)) ht0 htT
      simp only [intervalDomainLift, mem_Icc, Std.le_refl, zero_le_one, and_self, ↓reduceDIte,
                 Icc.mk_zero, gt_iff_lt] at hsimpa ⊢; exact hsimpa
    have hU0le : U0 ≤ M := by
      dsimp [U0]
      have hsimpa := hu_le (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : intervalDomainPoint)
      simp only [intervalDomainLift, mem_Icc, Std.le_refl, zero_le_one, and_self, ↓reduceDIte,
                 Icc.mk_zero, ge_iff_le] at hsimpa ⊢; exact hsimpa
    have hV0 : 0 ≤ V0 := by
      dsimp [V0]
      have hsimpa := hsol.v_nonneg (x := (⟨0, ⟨le_rfl, zero_le_one⟩⟩ :
          intervalDomainPoint)) ht0 htT
      simp only [intervalDomainLift, mem_Icc, Std.le_refl, zero_le_one, and_self, ↓reduceDIte,
                 Icc.mk_zero, ge_iff_le] at hsimpa ⊢; exact hsimpa
    have hr := vReactionM_abs_le_Icc hsol ht0 htT hM hu_le 0
      ⟨le_rfl, zero_le_one⟩
    have hB : 0 ≤ p.ν * M ^ p.γ :=
      mul_nonneg p.hν.le (Real.rpow_nonneg hM _)
    have hG : |G| ≤ Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β
        (p.ν * M ^ p.γ) := by
      exact Chemotaxis.MinPersistenceAtoms.flux_coeff_bound
        p.hβ hB hV0 (by simp [hB]) (by simpa [r] using hr)
    have hpow : U0 ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
      Real.rpow_le_rpow hU0.le hU0le (by linarith)
    rw [show |g| = U0 ^ (p.m - 1) * |G| by
      simp [g, abs_of_nonneg (Real.rpow_nonneg hU0.le _)]]
    exact mul_le_mul hpow hG (abs_nonneg G) (Real.rpow_nonneg hM _)
  · have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
    have hclosed := hsol.regularity.2.2.2.2.1 t ht
    have hdu : deriv (intervalDomainLift (u t)) 0 = 0 := hclosed.1.2.1
    have hdv : deriv (intervalDomainLift (v t)) 0 = 0 := hclosed.2.2.1
    have hU0 : 0 < U0 := by
      dsimp [U0]
      have hsimpa := hsol.u_pos_prime (x := (⟨0, ⟨le_rfl, zero_le_one⟩⟩ :
          intervalDomainPoint)) ht0 htT
      simp only [intervalDomainLift, mem_Icc, Std.le_refl, zero_le_one, and_self, ↓reduceDIte,
                 Icc.mk_zero, gt_iff_lt] at hsimpa ⊢; exact hsimpa
    have hfac : classicalChemDivMPhysicalRep p u v t 0 = U0 * g := by
      simp only [classicalChemDivMPhysicalRep]
      dsimp [U0, V0, r, G, g]
      have hpow : intervalDomainLift (u t) 0 ^ p.m =
          intervalDomainLift (u t) 0 ^ (p.m - 1) *
            intervalDomainLift (u t) 0 :=
        rpow_eq_rpow_sub_one_mul hU0
      rw [hdu, hdv, hpow]
      ring
    have hcont := classicalChemDivMPhysicalRep_continuousOn_Icc
      hsol ht0 htT
    have hlim : Tendsto (classicalChemDivMPhysicalRep p u v t)
        (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1))
        (nhds (classicalChemDivMPhysicalRep p u v t 0)) :=
      (hcont 0 ⟨le_rfl, zero_le_one⟩).mono_left
        (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    rw [hfac] at hlim
    simpa [U0, g] using Filter.Tendsto.congr'
      (boundaryChemDivMReal_eq_physicalRep_eventually hsol ht0 htT).symm hlim
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Right endpoint analogue of `boundaryChemDivM_left_limit_factor`. -/
theorem boundaryChemDivM_right_limit_factor
    {p : CM2Params} {T t M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u t x ≤ M) :
    ∃ g : ℝ,
      |g| ≤ M ^ (p.m - 1) *
        Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β (p.ν * M ^ p.γ) ∧
      Tendsto (boundaryChemDivMReal p (u t) (v t))
        (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1))
        (nhds (intervalDomainLift (u t) 1 * g)) := by
  let U1 := intervalDomainLift (u t) 1
  let V1 := intervalDomainLift (v t) 1
  let r := p.μ * V1 - p.ν * U1 ^ p.γ
  let G := -p.β * (1 + V1) ^ (-p.β - 1) * (0 : ℝ) ^ 2 +
    (1 + V1) ^ (-p.β) * r
  let g := U1 ^ (p.m - 1) * G
  refine ⟨g, ?_, ?_⟩
  · have hU1 : 0 < U1 := by
      dsimp [U1]
      have hsimpa := hsol.u_pos_prime (x := (⟨1, ⟨zero_le_one, le_rfl⟩⟩ :
          intervalDomainPoint)) ht0 htT
      simp only [intervalDomainLift, mem_Icc, zero_le_one, Std.le_refl, and_self, ↓reduceDIte,
                 Icc.mk_one, gt_iff_lt] at hsimpa ⊢; exact hsimpa
    have hU1le : U1 ≤ M := by
      dsimp [U1]
      have hsimpa := hu_le (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : intervalDomainPoint)
      simp only [intervalDomainLift, mem_Icc, zero_le_one, Std.le_refl, and_self, ↓reduceDIte,
                 Icc.mk_one, ge_iff_le] at hsimpa ⊢; exact hsimpa
    have hV1 : 0 ≤ V1 := by
      dsimp [V1]
      have hsimpa := hsol.v_nonneg (x := (⟨1, ⟨zero_le_one, le_rfl⟩⟩ :
          intervalDomainPoint)) ht0 htT
      simp only [intervalDomainLift, mem_Icc, zero_le_one, Std.le_refl, and_self, ↓reduceDIte,
                 Icc.mk_one, ge_iff_le] at hsimpa ⊢; exact hsimpa
    have hr := vReactionM_abs_le_Icc hsol ht0 htT hM hu_le 1
      ⟨zero_le_one, le_rfl⟩
    have hB : 0 ≤ p.ν * M ^ p.γ :=
      mul_nonneg p.hν.le (Real.rpow_nonneg hM _)
    have hG : |G| ≤ Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β
        (p.ν * M ^ p.γ) := by
      exact Chemotaxis.MinPersistenceAtoms.flux_coeff_bound
        p.hβ hB hV1 (by simp [hB]) (by simpa [r] using hr)
    have hpow : U1 ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
      Real.rpow_le_rpow hU1.le hU1le (by linarith)
    rw [show |g| = U1 ^ (p.m - 1) * |G| by
      simp [g, abs_of_nonneg (Real.rpow_nonneg hU1.le _)]]
    exact mul_le_mul hpow hG (abs_nonneg G) (Real.rpow_nonneg hM _)
  · have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
    have hclosed := hsol.regularity.2.2.2.2.1 t ht
    have hdu : deriv (intervalDomainLift (u t)) 1 = 0 := hclosed.1.2.2
    have hdv : deriv (intervalDomainLift (v t)) 1 = 0 := hclosed.2.2.2
    have hU1 : 0 < U1 := by
      dsimp [U1]
      have hsimpa := hsol.u_pos_prime (x := (⟨1, ⟨zero_le_one, le_rfl⟩⟩ :
          intervalDomainPoint)) ht0 htT
      simp only [intervalDomainLift, mem_Icc, zero_le_one, Std.le_refl, and_self, ↓reduceDIte,
                 Icc.mk_one, gt_iff_lt] at hsimpa ⊢; exact hsimpa
    have hfac : classicalChemDivMPhysicalRep p u v t 1 = U1 * g := by
      simp only [classicalChemDivMPhysicalRep]
      dsimp [U1, V1, r, G, g]
      have hpow : intervalDomainLift (u t) 1 ^ p.m =
          intervalDomainLift (u t) 1 ^ (p.m - 1) *
            intervalDomainLift (u t) 1 :=
        rpow_eq_rpow_sub_one_mul hU1
      rw [hdu, hdv, hpow]
      ring
    have hcont := classicalChemDivMPhysicalRep_continuousOn_Icc
      hsol ht0 htT
    have hlim : Tendsto (classicalChemDivMPhysicalRep p u v t)
        (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1))
        (nhds (classicalChemDivMPhysicalRep p u v t 1)) :=
      (hcont 1 ⟨zero_le_one, le_rfl⟩).mono_left
        (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
    rw [hfac] at hlim
    simpa [U1, g] using Filter.Tendsto.congr'
      (boundaryChemDivMReal_eq_physicalRep_eventually hsol ht0 htT).symm hlim
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end

section
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverSpatialC2
noncomputable section
open Chemotaxis.PDE
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **`ContDiffOn` on `[0,1]`** for the resolver cosine series, the `Icc`-restricted
form of `resolverR_contDiff_two`. -/
theorem resolverR_contDiffOn_Icc
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) :
    ContDiffOn ℝ 2
      (fun x : ℝ => ∑' k : ℕ,
        (intervalNeumannResolverCoeff p u k).re * cosineMode k x)
      (Set.Icc (0 : ℝ) 1) :=
  (resolverR_contDiff_two hdecay).contDiffOn
end
end Chemotaxis.IntervalResolverSpatialC2
end

section
open Chemotaxis.Paper2
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE (intervalNeumannResolverWeight intervalNeumannResolverWeight_nonneg)
open Chemotaxis.IntervalResolverSpatialC2 (resolverWeight_summable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Local target-time differentiation of a resolver-weighted cosine series.

On an open preconnected time set `I`, assume each coefficient `a · k` has
derivative `adot · k`, while coefficient values and derivatives have bounds
uniform in `k` and time.  Summability of the resolver weights then gives
termwise differentiation at every target time in `I`.

The constants need not be separately assumed nonnegative: the proof uses
`|A|` and `|D|` as summable majorants. -/
theorem resolverWeightedCosineSeries_hasDerivAt_of_local_uniform
    (p : CM2Params) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_preconnected : IsPreconnected I)
    {a adot : ℝ → ℕ → ℝ} {A D : ℝ}
    (ha_deriv : ∀ k s, s ∈ I →
      HasDerivAt (fun r : ℝ => a r k) (adot s k) s)
    (ha_bound : ∀ s ∈ I, ∀ k, |a s k| ≤ A)
    (hadot_bound : ∀ s ∈ I, ∀ k, |adot s k| ≤ D)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∑' k : ℕ,
        a s k * intervalNeumannResolverWeight p k * cosineMode k x)
      (∑' k : ℕ,
        adot t k * intervalNeumannResolverWeight p k * cosineMode k x)
      t := by
  let derivMajorant : ℕ → ℝ := fun k =>
    |D| * intervalNeumannResolverWeight p k
  have hderivMajorant : Summable derivMajorant := by
    simpa [derivMajorant] using
      (resolverWeight_summable p).mul_left |D|
  have hterm_deriv : ∀ k s, s ∈ I →
      HasDerivAt
        (fun r : ℝ =>
          a r k * intervalNeumannResolverWeight p k * cosineMode k x)
        (adot s k * intervalNeumannResolverWeight p k * cosineMode k x) s := by
    intro k s hs
    simpa only [mul_assoc] using
      (ha_deriv k s hs).mul_const
        (intervalNeumannResolverWeight p k * cosineMode k x)
  have hterm_deriv_bound : ∀ k s, s ∈ I →
      ‖adot s k * intervalNeumannResolverWeight p k * cosineMode k x‖ ≤
        derivMajorant k := by
    intro k s hs
    rw [Real.norm_eq_abs]
    have hweight : 0 ≤ intervalNeumannResolverWeight p k :=
      intervalNeumannResolverWeight_nonneg p k
    have hDk : |adot s k| ≤ |D| :=
      (hadot_bound s hs k).trans (le_abs_self D)
    have hcos : |cosineMode k x| ≤ 1 := by
      unfold cosineMode
      exact Real.abs_cos_le_one _
    calc
      |adot s k * intervalNeumannResolverWeight p k * cosineMode k x|
          = |adot s k| * intervalNeumannResolverWeight p k *
              |cosineMode k x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hweight]
      _ ≤ |D| * intervalNeumannResolverWeight p k * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hDk hweight) hcos
            (abs_nonneg _) (mul_nonneg (abs_nonneg D) hweight)
      _ = derivMajorant k := by simp [derivMajorant]
  have hvalue_summable : Summable (fun k : ℕ =>
      a t k * intervalNeumannResolverWeight p k * cosineMode k x) := by
    apply Summable.of_norm_bounded
      (g := fun k : ℕ => |A| * intervalNeumannResolverWeight p k)
      ((resolverWeight_summable p).mul_left |A|)
    intro k
    rw [Real.norm_eq_abs]
    have hweight : 0 ≤ intervalNeumannResolverWeight p k :=
      intervalNeumannResolverWeight_nonneg p k
    have hAk : |a t k| ≤ |A| :=
      (ha_bound t ht k).trans (le_abs_self A)
    have hcos : |cosineMode k x| ≤ 1 := by
      unfold cosineMode
      exact Real.abs_cos_le_one _
    calc
      |a t k * intervalNeumannResolverWeight p k * cosineMode k x|
          = |a t k| * intervalNeumannResolverWeight p k *
              |cosineMode k x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hweight]
      _ ≤ |A| * intervalNeumannResolverWeight p k * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hAk hweight) hcos
            (abs_nonneg _) (mul_nonneg (abs_nonneg A) hweight)
      _ = |A| * intervalNeumannResolverWeight p k := by ring
  exact hasDerivAt_tsum_of_isPreconnected
    hderivMajorant hI_open hI_preconnected
    hterm_deriv hterm_deriv_bound ht hvalue_summable ht
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of a resolver-weighted cosine series on a time-space slab.

Each coefficient is only required to be continuous on the supplied time set
`I`; a single bound uniform in time and mode yields the Weierstrass majorant
`|A| * resolverWeight k`. -/
theorem resolverWeightedCosineSeries_continuousOn_prod_Icc
    (p : CM2Params) {I : Set ℝ} {a : ℝ → ℕ → ℝ} {A : ℝ}
    (ha_cont : ∀ k, ContinuousOn (fun s : ℝ => a s k) I)
    (ha_bound : ∀ s ∈ I, ∀ k, |a s k| ≤ A) :
    ContinuousOn
      (fun q : ℝ × ℝ => ∑' k : ℕ,
        a q.1 k * intervalNeumannResolverWeight p k * cosineMode k q.2)
      (I ×ˢ Set.Icc (0 : ℝ) 1) := by
  apply continuousOn_tsum
  · intro k
    have htime : ContinuousOn (fun q : ℝ × ℝ => a q.1 k)
        (I ×ˢ Set.Icc (0 : ℝ) 1) :=
      (ha_cont k).comp continuous_fst.continuousOn
        (fun q hq => (Set.mem_prod.mp hq).1)
    have hcos : Continuous (fun q : ℝ × ℝ => cosineMode k q.2) := by
      unfold cosineMode
      fun_prop
    exact (htime.mul continuousOn_const).mul hcos.continuousOn
  · exact (resolverWeight_summable p).mul_left |A|
  · intro k q hq
    obtain ⟨ht, _hx⟩ := Set.mem_prod.mp hq
    rw [Real.norm_eq_abs]
    have hweight : 0 ≤ intervalNeumannResolverWeight p k :=
      intervalNeumannResolverWeight_nonneg p k
    have hAk : |a q.1 k| ≤ |A| :=
      (ha_bound q.1 ht k).trans (le_abs_self A)
    have hcos : |cosineMode k q.2| ≤ 1 := by
      unfold cosineMode
      exact Real.abs_cos_le_one _
    calc
      |a q.1 k * intervalNeumannResolverWeight p k * cosineMode k q.2|
          = |a q.1 k| * intervalNeumannResolverWeight p k *
              |cosineMode k q.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hweight]
      _ ≤ |A| * intervalNeumannResolverWeight p k * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hAk hweight) hcos
            (abs_nonneg _) (mul_nonneg (abs_nonneg A) hweight)
      _ = |A| * intervalNeumannResolverWeight p k := by ring
end Chemotaxis.Paper2
end
end

section
open MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalMildSourceDecay
open Chemotaxis.IntervalResolverLaplacianTransfer
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.CosineSpectrum
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalCoupledRegularityBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Positivity of the concrete resolver from a nonnegative continuous slice. -/
theorem coupledChemical_nonneg
    (p : CM2Params) {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hu_nonneg :
      ∀ t, 0 < t → t < T → ∀ x : intervalDomainPoint, 0 ≤ u t x)
    (hu_cont : ∀ t, 0 < t → t < T → Continuous (u t))
    {t : ℝ} (ht : 0 < t) (htT : t < T) (x : intervalDomainPoint) :
    0 ≤ coupledChemicalConcentration p u t x := by
  unfold coupledChemicalConcentration
  have hw_cont : Continuous (u t) := hu_cont t ht htT
  have hw_nonneg : ∀ y : intervalDomainPoint, 0 ≤ u t y :=
    hu_nonneg t ht htT
  have hcont_on :
      ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict :
        Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift (u t)) =
          u t := by
      ext ⟨y, hy⟩
      simp [Set.domRestrict, intervalDomainLift, hy]
    rw [hrestrict]
    exact hw_cont
  have hcont_src :
      Continuous (fun y : intervalDomainPoint => p.ν * (u t y) ^ p.γ) :=
    continuous_const.mul (hw_cont.rpow_const (fun _ => Or.inr p.hγ.le))
  set clip : ℝ → intervalDomainPoint := fun y =>
    ⟨max 0 (min y 1), le_max_left 0 _,
      max_le (by norm_num) (min_le_right y 1)⟩
  have hclip_cont : Continuous clip :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_id.min continuous_const)) _
  set f : ℝ → ℝ :=
    (fun y : intervalDomainPoint => p.ν * (u t y) ^ p.γ) ∘ clip
  have hf_cont : Continuous f := hcont_src.comp hclip_cont
  have hf_nonneg : ∀ z, 0 ≤ f z := fun _ =>
    mul_nonneg p.hν.le (Real.rpow_nonneg (hw_nonneg _) _)
  have hf_coeff : ∀ k, cosineCoeffs f k =
      (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    intro k
    have hsrc_eq :
        (intervalNeumannResolverSourceCoeff p (u t) k).re =
          cosineCoeffs (fun y => p.ν * intervalDomainLift (u t) y ^ p.γ) k := by
      simp [cosineCoeffs, intervalNeumannResolverSourceCoeff,
        Complex.ofReal_re]
    rw [hsrc_eq]
    exact _root_.Chemotaxis.Paper2.cosineCoeffs_congr_on_Icc (fun y hy => by
      simp only [f, Function.comp, clip]
      have hclip_eq : max 0 (min y 1) = y := by
        rw [min_eq_left hy.2, max_eq_right hy.1]
      simp only [hclip_eq, intervalDomainLift, dif_pos hy]) k
  have ha_sq : Summable (fun k => (cosineCoeffs f k) ^ 2) := by
    have h := resolverSourceCoeff_re_sq_summable_of_continuousOn p hcont_on
    simp only [intervalNeumannResolverSourceCoeff_zero, sub_zero] at h
    exact h.congr (fun k => by rw [hf_coeff])
  exact intervalNeumannResolverR_nonneg_of_nonneg_source
    hf_cont hf_nonneg hf_coeff ha_sq x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Cosine source-value reconstruction for a closed `C²` positive slice. -/
theorem sourceValue_eq_powerSource_of_closedC2_neumann
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift u x)
    (y : intervalDomainPoint) :
    intervalNeumannResolverSourceValue p u y =
      p.ν * intervalDomainLift u y.1 ^ p.γ := by
  classical
  set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift u x ^ p.γ with hg
  have hC2g : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1) := by
    simpa [g] using powerSource_contDiffOn_Icc (p := p) hC2 hpos
  have hbc0 : deriv g 0 = 0 := by
    simpa [g] using
      powerSource_deriv_endpoint_eq_zero (p := p) (u := u) hpos (Or.inl rfl)
  have hbc1 : deriv g 1 = 0 := by
    simpa [g] using
      powerSource_deriv_endpoint_eq_zero (p := p) (u := u) hpos (Or.inr rfl)
  obtain ⟨htend0, htend1⟩ :=
    powerSource_deriv_tendsto_endpoint_of_neumann
      (p := p) (u := u) hC2 hpos hN0 hN1
  have hgC0 : ContinuousOn g (Set.Icc (0 : ℝ) 1) := hC2g.continuousOn
  set G : ℝ → ℝ := fun x => g (clamp01 x) with hGdef
  have hGcont : Continuous G := by
    refine continuousOn_univ.mp ?_
    refine hgC0.comp clamp01_continuous.continuousOn ?_
    intro x _; exact clamp01_mem x
  have hGeqOn : ∀ x ∈ Set.Icc (0 : ℝ) 1, G x = g x := by
    intro x hx
    change g (clamp01 x) = g x
    rw [clamp01_eq_self hx]
  have hGsum : Summable (fun n : ℤ => fourierCoeff (reflCircle G) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hGcont hC2g hGeqOn htend0 htend1 hbc0 hbc1
  have hcoeff_eq : ∀ k : ℕ,
      (intervalNeumannResolverSourceCoeff p u k).re = cosineCoeffs G k := by
    intro k
    have h1 : (intervalNeumannResolverSourceCoeff p u k).re =
        cosineCoeffs g k := by
      simp only [intervalNeumannResolverSourceCoeff, Complex.ofReal_re,
        cosineCoeffs, hg]
    rw [h1]
    exact _root_.Chemotaxis.Paper2.cosineCoeffs_congr_on_Icc (fun x hx => (hGeqOn x hx).symm) k
  set S : ℝ → ℝ := fun x =>
    ∑' k : ℕ, (intervalNeumannResolverSourceCoeff p u k).re *
      Real.cos ((k : ℝ) * Real.pi * x) with hSdef
  have habs : Summable fun k : ℕ => |cosineCoeffs G k| :=
    intervalCosineCoeff_summable_abs G hGcont hGsum
  have habs' :
      Summable fun k : ℕ => |(intervalNeumannResolverSourceCoeff p u k).re| := by
    refine habs.congr (fun k => ?_)
    rw [hcoeff_eq]
  have hScont : Continuous S := by
    refine continuous_tsum (fun k => ?_) habs' (fun k x => ?_)
    · exact continuous_const.mul (Real.continuous_cos.comp (by fun_prop))
    · rw [Real.norm_eq_abs, abs_mul]
      have hcos : |Real.cos ((k : ℝ) * Real.pi * x)| ≤ 1 :=
        Real.abs_cos_le_one _
      calc |(intervalNeumannResolverSourceCoeff p u k).re| *
              |Real.cos ((k : ℝ) * Real.pi * x)|
          ≤ |(intervalNeumannResolverSourceCoeff p u k).re| * 1 :=
            mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
        _ = |(intervalNeumannResolverSourceCoeff p u k).re| := mul_one _
  have hSeq_int : ∀ x ∈ Set.Ioo (0 : ℝ) 1, S x = g x := by
    intro x hx
    have hinv :
        HasSum (fun k => unitIntervalCosineMode k x * cosineCoeffs G k) (G x) :=
      intervalCosine_hasSum_pointwise G hGcont hx hGsum
    have hterm : ∀ k : ℕ,
        unitIntervalCosineMode k x * cosineCoeffs G k =
          (intervalNeumannResolverSourceCoeff p u k).re *
            Real.cos ((k : ℝ) * Real.pi * x) := by
      intro k
      rw [← hcoeff_eq k]
      unfold unitIntervalCosineMode
      ring
    have hinv' :
        HasSum
          (fun k => (intervalNeumannResolverSourceCoeff p u k).re *
            Real.cos ((k : ℝ) * Real.pi * x))
          (G x) :=
      hinv.congr_fun (fun k => (hterm k).symm)
    have hSx : S x = G x := hinv'.tsum_eq
    rw [hSx, hGeqOn x (Set.Ioo_subset_Icc_self hx)]
  have hSeq_closed : ∀ x ∈ Set.Icc (0 : ℝ) 1, S x = g x := by
    have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Ioo_subset_Icc_self
    have hts : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := hcl.ge
    have hEq : Set.EqOn S g (Set.Ioo (0 : ℝ) 1) := fun x hx => hSeq_int x hx
    have hclosed : Set.EqOn S g (Set.Icc (0 : ℝ) 1) :=
      hEq.of_subset_closure hScont.continuousOn hgC0 hsub hts
    intro x hx
    exact hclosed hx
  change S y.1 = g y.1
  exact hSeq_closed y.1 y.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Convert closed `C²` and endpoint derivative limits into the formal
`normalDeriv = 0` boundary statement. -/
theorem normalDeriv_zero_of_closedC2_neumann
    {w : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift w) (Set.Icc (0 : ℝ) 1))
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.boundary) :
    intervalDomain.normalDeriv w x = 0 := by
  change intervalDomainNormalDeriv w x = 0
  have hdiff : DifferentiableOn ℝ (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) :=
    (hC2.differentiableOn (by norm_num)).mono Set.Ioo_subset_Icc_self
  have hcont0 :
      ContinuousWithinAt (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) 0 :=
    (hC2.continuousOn 0 (by constructor <;> norm_num)).mono
      Set.Ioo_subset_Icc_self
  have hcont1 :
      ContinuousWithinAt (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) 1 :=
    (hC2.continuousOn 1 (by constructor <;> norm_num)).mono
      Set.Ioo_subset_Icc_self
  have hmem0 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num,
      fun z hz => ⟨hz.2, hz.1⟩⟩
  have hmem1 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, by norm_num,
      fun z hz => ⟨hz.1, hz.2⟩⟩
  rcases hx with h0 | h1
  · unfold intervalDomainNormalDeriv
    rw [if_pos h0]
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont0 hmem0 hN0).derivWithin
      (uniqueDiffWithinAt_Ici (0 : ℝ))
  · unfold intervalDomainNormalDeriv
    rw [if_neg (by rw [h1]; norm_num), if_pos h1]
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont1 hmem1 hN1).derivWithin
      (uniqueDiffWithinAt_Iic (1 : ℝ))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The resolver laplacian equals the `RLap` series on the open interval. -/
theorem resolver_laplacian_eq_RLap_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.inside) :
    intervalDomain.laplacian (intervalNeumannResolverR p u) x =
      intervalNeumannResolverRLap p u x := by
  change intervalDomainLaplacian (intervalNeumannResolverR p u) x =
    intervalNeumannResolverRLap p u x
  unfold intervalDomainLaplacian
  have hxIcc : x.1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hloc :
      deriv (intervalDomainLift (intervalNeumannResolverR p u))
        =ᶠ[𝓝 x.1] resolverGradReal p u := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
    classical
    set S : ℝ → ℝ := fun z =>
      ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
        Real.cos ((k : ℝ) * Real.pi * z) with hS
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
    have hSderiv :
        HasDerivAt S (intervalNeumannResolverRGrad p u ⟨y, hyIcc⟩) y := by
      rw [hS]
      exact solution_resolver_grad_hasDerivAt_of_sourceDecay hdecay hyIcc
    have hEq : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        intervalDomainLift (intervalNeumannResolverR p u) z = S z := by
      intro z hz
      have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
      simp only [intervalDomainLift, hzIcc, dif_pos]
      rw [resolverR_apply_eq, hS]
    have hlocS : intervalDomainLift (intervalNeumannResolverR p u) =ᶠ[𝓝 y] S := by
      refine Filter.eventuallyEq_of_mem ?_ hEq
      exact IsOpen.mem_nhds isOpen_Ioo hy
    rw [hlocS.deriv_eq, hSderiv.deriv, resolverGradReal_eq p u ⟨y, hyIcc⟩]
  rw [hloc.deriv_eq]
  exact deriv_resolverGradReal_eq_RLap hdecay hxIcc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The concrete resolver has zero formal normal derivative on the boundary. -/
theorem resolver_normalDeriv_zero_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.boundary) :
    intervalDomain.normalDeriv (intervalNeumannResolverR p u) x = 0 := by
  classical
  change intervalDomainNormalDeriv (intervalNeumannResolverR p u) x = 0
  set S : ℝ → ℝ := fun z =>
    ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
      Real.cos ((k : ℝ) * Real.pi * z) with hS
  have hS0 : HasDerivWithinAt S 0 (Set.Ici (0 : ℝ)) 0 := by
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have h := solution_resolver_grad_hasDerivAt_of_sourceDecay hdecay h0Icc
    have hgrad0 : intervalNeumannResolverRGrad p u ⟨0, h0Icc⟩ = 0 := by
      rw [resolverRGrad_apply_eq]
      have hzero :
          (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
            (-((k : ℝ) * Real.pi) *
              Real.sin ((k : ℝ) * Real.pi * (0 : ℝ)))) =
            fun _ => (0 : ℝ) := by
        funext k
        simp
      rw [hzero, tsum_zero]
    have hderiv : HasDerivAt S 0 0 := by
      simpa [S] using h.congr_deriv hgrad0
    exact hderiv.hasDerivWithinAt
  have hS1 : HasDerivWithinAt S 0 (Set.Iic (1 : ℝ)) 1 := by
    have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have h := solution_resolver_grad_hasDerivAt_of_sourceDecay hdecay h1Icc
    have hgrad1 : intervalNeumannResolverRGrad p u ⟨1, h1Icc⟩ = 0 := by
      rw [resolverRGrad_apply_eq]
      have hzero :
          (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
            (-((k : ℝ) * Real.pi) *
              Real.sin ((k : ℝ) * Real.pi * (1 : ℝ)))) =
            fun _ => (0 : ℝ) := by
        funext k
        have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using Real.sin_nat_mul_pi k
        simp [hsin]
      rw [hzero, tsum_zero]
    have hderiv : HasDerivAt S 0 1 := by
      simpa [S] using h.congr_deriv hgrad1
    exact hderiv.hasDerivWithinAt
  have hEq0 :
      intervalDomainLift (intervalNeumannResolverR p u)
        =ᶠ[nhdsWithin (0 : ℝ) (Set.Ici 0)] S := by
    have hnear :
        ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ici 0),
          y ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with y hy0 hy1 using ⟨hy0, hy1⟩
    filter_upwards [hnear] with y hy
    simp only [intervalDomainLift, hy, dif_pos]
    rw [resolverR_apply_eq, hS]
  have hEq1 :
      intervalDomainLift (intervalNeumannResolverR p u)
        =ᶠ[nhdsWithin (1 : ℝ) (Set.Iic 1)] S := by
    have hnear :
        ∀ᶠ y in nhdsWithin (1 : ℝ) (Set.Iic 1),
          y ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with y hy1 hy0 using ⟨hy0, hy1⟩
    filter_upwards [hnear] with y hy
    simp only [intervalDomainLift, hy, dif_pos]
    rw [resolverR_apply_eq, hS]
  rcases hx with h0 | h1
  · unfold intervalDomainNormalDeriv
    rw [if_pos h0]
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hEqAt0 : intervalDomainLift (intervalNeumannResolverR p u) 0 = S 0 := by
      simp only [intervalDomainLift, h0Icc, dif_pos]
      rw [resolverR_apply_eq, hS]
    exact (hS0.congr_of_eventuallyEq hEq0 hEqAt0).derivWithin
      (uniqueDiffWithinAt_Ici (0 : ℝ))
  · unfold intervalDomainNormalDeriv
    rw [if_neg (by rw [h1]; norm_num), if_pos h1]
    have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hEqAt1 : intervalDomainLift (intervalNeumannResolverR p u) 1 = S 1 := by
      simp only [intervalDomainLift, h1Icc, dif_pos]
      rw [resolverR_apply_eq, hS]
    exact (hS1.congr_of_eventuallyEq hEq1 hEqAt1).derivWithin
      (uniqueDiffWithinAt_Iic (1 : ℝ))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The concrete resolver solves the elliptic PDE once `u` has closed `C²`
and homogeneous endpoint derivative data. -/
theorem coupledChemical_ellipticPDE_of_closedC2_neumann
    (p : CM2Params) {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hpos : ∀ t x, 0 < t → t < T → 0 < u t x)
    (hC2 : ∀ t, 0 < t → t < T →
      ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1))
    (hN0 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :
    ∀ t x, 0 < t → t < T → x ∈ intervalDomain.inside →
      0 = intervalDomain.laplacian (coupledChemicalConcentration p u t) x
        - p.μ * coupledChemicalConcentration p u t x
        + p.ν * (u t x) ^ p.γ := by
  intro t x ht htT hx
  have hpos_lift : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) y := by
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos]
    exact hpos t ⟨y, hy⟩ ht htT
  have hdecay : SourceCoeffQuadraticDecay p (u t) :=
    sourceCoeffQuadraticDecay_of_closedC2_neumann_slice
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hpos_lift
  have hRLap := intervalNeumannResolverRLap_elliptic_identity hdecay x
  have hlap :
      intervalDomain.laplacian (coupledChemicalConcentration p u t) x =
        intervalNeumannResolverRLap p (u t) x := by
    unfold coupledChemicalConcentration
    exact resolver_laplacian_eq_RLap_of_sourceDecay hdecay hx
  have hsource :
      intervalNeumannResolverSourceValue p (u t) x =
        p.ν * intervalDomainLift (u t) x.1 ^ p.γ :=
    sourceValue_eq_powerSource_of_closedC2_neumann
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hpos_lift x
  have hxIcc : x.1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  rw [hlap, hRLap, hsource]
  have hxsub : (⟨x.1, hxIcc⟩ : intervalDomainPoint) = x := Subtype.ext rfl
  simp only [coupledChemicalConcentration, intervalDomainLift, hxIcc, dif_pos]
  rw [hxsub]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Boundary conditions for `u` and its concrete resolver from closed `C²`
and homogeneous endpoint derivative data for `u`. -/
theorem coupledChemical_neumannBC_of_closedC2_neumann
    (p : CM2Params) {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hpos : ∀ t x, 0 < t → t < T → 0 < u t x)
    (hC2 : ∀ t, 0 < t → t < T →
      ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1))
    (hN0 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :
    ∀ t x, 0 < t → t < T → x ∈ intervalDomain.boundary →
      intervalDomain.normalDeriv (u t) x = 0 ∧
      intervalDomain.normalDeriv (coupledChemicalConcentration p u t) x = 0 := by
  intro t x ht htT hx
  have hpos_lift : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) y := by
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos]
    exact hpos t ⟨y, hy⟩ ht htT
  have hdecay : SourceCoeffQuadraticDecay p (u t) :=
    sourceCoeffQuadraticDecay_of_closedC2_neumann_slice
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hpos_lift
  constructor
  · exact normalDeriv_zero_of_closedC2_neumann
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hx
  · change intervalDomainNormalDeriv (coupledChemicalConcentration p u t) x = 0
    unfold coupledChemicalConcentration
    exact resolver_normalDeriv_zero_of_sourceDecay hdecay hx
end Chemotaxis.IntervalCoupledRegularityBootstrap
end
end

section
open Chemotaxis.PDE
open MeasureTheory Filter Topology
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondPointWeight)
open Chemotaxis.IntervalDuhamelClosedC2 (cosineCoeffSeries_contDiff_two cosineCoeffSeries_deriv2_eq
  cosineCoeffSeries_grad_hasDerivAt unitIntervalCosineHeatValue_spatial_second_deriv
  unitIntervalCosineHeatSecondPointWeight_eq_neg_eigenvalue_mul)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The propagator's second `x`-derivative equals the spectral second value on the
OPEN interval, via an open-neighbourhood `deriv`-congruence: `S(σ)h` and the
cosine heat value agree on the open `Ioo 0 1` (`…_eq_cosineHeatValue_Icc`), hence so
do their first derivatives near each interior point, hence the second derivatives at
each interior point coincide.  The spectral side is then `unitIntervalCosineHeatSecondValue`
(`unitIntervalCosineHeatValue_spatial_second_deriv`). -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  -- The two functions agree on the open set `Ioo 0 1`.
  have hEqOn : Set.EqOn (fun w : ℝ => intervalFullSemigroupOperator σ h w)
      (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) (Set.Ioo (0:ℝ) 1) :=
    fun w hw => intervalFullSemigroupOperator_eq_cosineHeatValue_Icc hσ hh hM
      (Set.Ioo_subset_Icc_self hw)
  -- first derivatives agree near every interior point.
  have hderiv1 : Set.EqOn
      (deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w))
      (deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w))
      (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hy) hEqOn)
  -- second derivatives at `x` coincide.
  have hstep : deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = deriv (fun z : ℝ => deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) z)
          x :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) hderiv1)
  rw [hstep, unitIntervalCosineHeatValue_spatial_second_deriv hσ hM]
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.FullKernelCosineExpansion
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst weightedHeatHessConst_nonneg
  cosineCoeffs)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondValue_continuous)
open Chemotaxis.Paper2 (intervalNeumannHeatSemigroup neumannHeat_Linf_to_Ctheta gradSmoothingConst
  gradSmoothingConst_nonneg intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The propagator's second `x`-derivative `∂ₓₓS(σ)h`, written as the spectral second
value `unitIntervalCosineHeatSecondValue σ ĥ` — a globally `C²` cosine series, hence
CONTINUOUS on all of `ℝ` (incl. the endpoints `0,1`).  On the OPEN interior the two
agree (`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo`); this spectral
form is the endpoint-robust representative used to close the `Icc` estimate. -/
theorem neumannHeatSecondValue_continuous {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    Continuous (fun x : ℝ => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x) :=
  unitIntervalCosineHeatSecondValue_continuous hσ hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The full Neumann semigroup only sees source values on `[0,1]`. -/
theorem intervalFullSemigroupOperator_congr_on_Icc {t : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y = g y) (x : ℝ) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  refine MeasureTheory.integral_congr_ae ?_
  rw [Chemotaxis.IntervalDomain.intervalMeasure]
  refine (MeasureTheory.ae_restrict_iff' (by
    simp [Chemotaxis.IntervalDomain.intervalSet])).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Chemotaxis.IntervalDomain.intervalSet] using hy
  simp [hfg y hyIcc]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The literal second derivative of the propagator equals the spectral second value
on the closed interval. -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv
        (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  set S : ℝ → ℝ := fun w => intervalFullSemigroupOperator σ h w with hS
  set F : ℝ → ℝ := fun w => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) w with hF
  have hS2 : ContDiff ℝ 2 S := by
    rw [hS]
    exact intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      hσ hh hM
  have hSderiv : ContDiff ℝ 1 (deriv S) := by
    simpa using (hS2.deriv' : ContDiff ℝ 1 (deriv S))
  have hLcont : Continuous (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) :=
    hSderiv.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hFcont : Continuous F := by
    rw [hF]
    exact neumannHeatSecondValue_continuous hσ hM
  have hEqOn : Set.EqOn
      (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) F
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    rw [hS, hF]
    exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo hσ hh hM hy
  have hclos := hEqOn.closure hLcont hFcont
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclos
  simpa [hS, hF] using hclos hx
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- At positive time, the target-time derivative of the full Neumann semigroup
is its literal second spatial derivative at every point of the closed interval.

This is the public endpoint-safe wrapper around
`unitIntervalCosineHeatValue_hasDerivAt_time` and
`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc`. -/
theorem intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    {t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs f n| ≤ M)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ => intervalFullSemigroupOperator r f x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator t f z) y) x)
      t := by
  have htime :
      HasDerivAt
        (fun r : ℝ => unitIntervalCosineHeatValue r (cosineCoeffs f) x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t :=
    Chemotaxis.IntervalDuhamelClosedC2.unitIntervalCosineHeatValue_hasDerivAt_time
      ht hM
  have htime_semigroup :
      HasDerivAt
        (fun r : ℝ => intervalFullSemigroupOperator r f x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t := by
    refine htime.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact
      Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
        hr hf hM hx
  rw [intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc ht hf hM hx]
  exact htime_semigroup
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Faithful subtype-datum form of the positive-time generator identity.

Continuity of `u₀` is the only datum hypothesis.  Compactness supplies a
coefficient bound internally.  The continuous clipped extension and the
zero-extension lift agree on `[0,1]`, which is all the full Neumann operator
sees. -/
theorem intervalFullSemigroupOperator_lift_hasDerivAt_time_secondDeriv_Icc
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : Continuous u₀)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ =>
        intervalFullSemigroupOperator r (intervalDomainLift u₀) x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ =>
          intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x)
      t := by
  let f : ℝ → ℝ := fun y => u₀ (unitClip y)
  have hf : Continuous f := hu₀.comp unitClip_continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ := max B 0
  have hC : 0 ≤ C := by
    exact le_max_right B 0
  have hf_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ C := by
    intro y hy
    have hyB := hB y hy
    rw [Real.norm_eq_abs] at hyB
    exact hyB.trans (le_max_left B 0)
  have hcoeff : ∀ n, |cosineCoeffs f n| ≤ 2 * C :=
    cosineCoeffs_abs_le_of_continuous_bounded hf.continuousOn hC hf_bound
  have hmain :=
    intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
      ht hf hcoeff hx
  have hlift_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift u₀ y = f y := by
    intro y hy
    simp [f, intervalDomainLift, hy, unitClip_of_mem hy]
  have hsemigroup : ∀ r z,
      intervalFullSemigroupOperator r (intervalDomainLift u₀) z =
        intervalFullSemigroupOperator r f z := by
    intro r z
    exact intervalFullSemigroupOperator_congr_on_Icc hlift_eq z
  have htime_eq :
      (fun r : ℝ =>
        intervalFullSemigroupOperator r (intervalDomainLift u₀) x) =
      (fun r : ℝ => intervalFullSemigroupOperator r f x) := by
    funext r
    exact hsemigroup r x
  have hspace_eq :
      (fun z : ℝ =>
        intervalFullSemigroupOperator t (intervalDomainLift u₀) z) =
      (fun z : ℝ => intervalFullSemigroupOperator t f z) := by
    funext z
    exact hsemigroup t z
  rw [htime_eq, hspace_eq]
  exact hmain
end Chemotaxis.Paper2
end
end

section
open MeasureTheory
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalCoupledRegularityBootstrap
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.IntervalFullKernelInterchange
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalSemigroupNeumann
open Chemotaxis.Paper2
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainClassicalRegularity_of_atoms
    {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (A : IntervalClassicalRegularityAtoms T u v) :
    intervalDomainClassicalRegularity T u v := by
  exact ⟨A.interiorC2, A.timeC1, A.jointTimeDeriv, A.neumannLimits,
    A.closedC2, A.closedJointTimeDeriv, A.jointValue⟩
end Chemotaxis.IntervalCoupledRegularityBootstrap
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The splice of two faithful general-`m` classical solutions agreeing on
the overlap is classical on every horizon covered by the restarted branch. -/
theorem piecewiseClassicalWorksM
    (p : CM2Params)
    {T₁ T₂ τ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hτ : 0 < τ) (hτT₁ : τ < T₁)
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (hovU : ∀ s, τ < s → s < T₁ → ∀ x, u₁ s x = u₂ (s - τ) x)
    (hovV : ∀ s, τ < s → s < T₁ → ∀ x, v₁ s x = v₂ (s - τ) x)
    {T' : ℝ} (hT' : 0 < T') (hT'le : T' ≤ τ + T₂) :
    IsPaper2ClassicalSolution intervalDomainM p T'
      (fun t x => if t < T₁ then u₁ t x else u₂ (t - τ) x)
      (fun t x => if t < T₁ then v₁ t x else v₂ (t - τ) x) := by
  exact splice_isClassical p hT₁ hT₂ hτ hτT₁ hsol₁ hsol₂ hovU hovV
    (fun _ _ => rfl) (fun _ _ => rfl) hT' hT'le
end Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical
end
end

section
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- At every positive lag, the target-time derivative of the conjugate
operator is its literal second spatial derivative, including at the two
Neumann endpoints. -/
theorem intervalConjugateKernelOperator_hasDerivAt_time_secondDeriv_Icc
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun q : ℝ => intervalConjugateKernelOperator q Q x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalConjugateKernelOperator r Q z) y) x)
      r := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z => intervalConjugateKernelOperator (r / 2) Q z
  have hBdiff : Differentiable ℝ B := fun z =>
    (Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
      hr2 hQint hQbound z).differentiableAt
  have hBcont : Continuous B := hBdiff.continuous
  obtain ⟨M, hM⟩ :=
    intervalConjugateKernelOperator_cosineCoeff_bounded hr2 hQcont
  have hheat := intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    (t := r / 2) (x := x) hr2 hBcont hM hx
  have hheat' :
      HasDerivAt
        (fun q : ℝ => intervalFullSemigroupOperator q B x)
        (deriv (fun y : ℝ => deriv
          (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) y) x)
        (r - r / 2) := by
    simpa only [show r - r / 2 = r / 2 by ring] using hheat
  have hshift : HasDerivAt (fun q : ℝ => q - r / 2) 1 r :=
    (hasDerivAt_id r).sub_const (r / 2)
  have hfactored :
      HasDerivAt
        (fun q : ℝ => intervalFullSemigroupOperator (q - r / 2) B x)
        (deriv (fun y : ℝ => deriv
          (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) y) x)
        r := by
    have hsimpa := hheat'.comp r hshift
    simp only [mul_one] at hsimpa ⊢; exact hsimpa
  have htimeEq :
      (fun q : ℝ => intervalFullSemigroupOperator (q - r / 2) B x) =ᶠ[nhds r]
        (fun q : ℝ => intervalConjugateKernelOperator q Q x) := by
    filter_upwards [Ioi_mem_nhds (by linarith : r / 2 < r)] with q hq
    have hlag : 0 < q - r / 2 := sub_pos.mpr hq
    simpa [B, show q - r / 2 + r / 2 = q by ring] using
      intervalFullSemigroupOperator_comp_conjugateKernel
        hlag hr2 hQcont hQint hQbound hx
  have hspaceEq :
      (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) =ᶠ[nhds x]
        (fun z : ℝ => intervalConjugateKernelOperator r Q z) := by
    simpa [B] using
      intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc
        hr hQcont hQint hQbound hx
  have hsecondEq :
      deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) y) x =
        deriv (fun y : ℝ => deriv
          (fun z : ℝ => intervalConjugateKernelOperator r Q z) y) x :=
    hspaceEq.deriv.deriv_eq
  rw [← hsecondEq]
  exact hfactored.congr_of_eventuallyEq htimeEq.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A positive lower lag gives one constant dominating the actual target-time
derivative of every later conjugate slice. -/
theorem intervalConjugateKernelOperator_timeDeriv_abs_le_of_lower
    {d r : ℝ} (hd : 0 < d) (hdr : d ≤ r)
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (fun q : ℝ => intervalConjugateKernelOperator q Q x) r| ≤
      (5 * Real.sqrt 2 / 2) * (d / 2) ^ (-(1 : ℝ)) *
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (d / 2) ^ (-(1 / 2) : ℝ) * CQ) := by
  have hr : 0 < r := hd.trans_le hdr
  have hd2 : 0 < d / 2 := by positivity
  have hhalf : d / 2 ≤ r / 2 := by linarith
  have hp1 : (r / 2) ^ (-(1 : ℝ)) ≤ (d / 2) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hd2 hhalf (by norm_num)
  have hp2 : (r / 2) ^ (-(1 / 2) : ℝ) ≤ (d / 2) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hd2 hhalf (by norm_num)
  have hCQ : 0 ≤ CQ := (abs_nonneg (Q 0)).trans (hQbound 0)
  rw [(intervalConjugateKernelOperator_hasDerivAt_time_secondDeriv_Icc
    hr hQcont hQint hQbound hx).deriv]
  refine (intervalConjugateKernelOperator_secondDeriv_abs_le_of_split_Icc
    hr hQcont hQint hQbound hx).trans ?_
  have hCmix : 0 ≤ 5 * Real.sqrt 2 / 2 := by positivity
  have hCg : 0 ≤
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left hp1 hCmix)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp2 hCg) hCQ)
    (mul_nonneg (mul_nonneg hCg (Real.rpow_nonneg (by positivity) _)) hCQ)
    (mul_nonneg hCmix (Real.rpow_nonneg (by positivity) _))
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff intervalNeumannResolverCoeff
  intervalNeumannResolverWeight)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded cosineCoeffs_hasDerivAt_of_smooth_param)
open Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint (cosineCoeffs_continuousOn_of_jointContinuousOn_Icc)
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The source coefficients stored by the concrete resolver are exactly the
cosine coefficients of `ν u^γ`. -/
theorem resolverSourceCoeff_re_eq_resolverPowerSourceCoeff
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ) :
    (intervalNeumannResolverSourceCoeff p (u t) k).re =
      resolverPowerSourceCoeff p u t k := by
  simp [resolverPowerSourceCoeff, resolverPowerSource,
    intervalNeumannResolverSourceCoeff, cosineCoeffs]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Closed-space series identity for the actual elliptic resolver. -/
theorem coupledChemicalConcentration_lift_eq_resolverPowerSeries
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalDomainLift (coupledChemicalConcentration p u t) x =
      ∑' k : ℕ, resolverPowerSourceCoeff p u t k *
        intervalNeumannResolverWeight p k * cosineMode k x := by
  let X : intervalDomainPoint := ⟨x, hx⟩
  have hR := Chemotaxis.IntervalResolverSpatialC2.resolverR_eq_cosineSeries
    (p := p) (u := u t) X
  simp only [coupledChemicalConcentration, intervalDomainLift, hx, dif_pos]
  rw [hR]
  apply tsum_congr
  intro k
  rw [Chemotaxis.IntervalResolverGradientTransfer.resolverCoeff_re_eq]
  rw [resolverSourceCoeff_re_eq_resolverPowerSourceCoeff]
  simp [intervalNeumannResolverWeight, div_eq_mul_inv, X, mul_assoc]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the power source on the positive-time closed slab. -/
theorem ResolverTimeFromJointUTData.powerSource_jointContinuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn (Function.uncurry (resolverPowerSource p u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hpow : ContinuousOn
      (fun q : ℝ × ℝ => intervalDomainLift (u q.1) q.2 ^ p.γ)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    H.jointValue.rpow_const (fun q hq => by
      obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
      exact Or.inl (ne_of_gt (H.positive q.1 ht q.2 hx)))
  exact continuousOn_const.mul hpow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the physical source derivative on the same slab. -/
theorem ResolverTimeFromJointUTData.powerSourceTimeDeriv_jointContinuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry (resolverPowerSourceTimeDeriv p u ut))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hpow : ContinuousOn
      (fun q : ℝ × ℝ => intervalDomainLift (u q.1) q.2 ^ (p.γ - 1))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    H.jointValue.rpow_const (fun q hq => by
      obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
      exact Or.inl (ne_of_gt (H.positive q.1 ht q.2 hx)))
  have hc : ContinuousOn (fun _ : ℝ × ℝ => p.ν * p.γ)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  exact ((hc.mul hpow).mul H.jointTimeDeriv).congr (by
    intro q _hq
    rfl)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise chain rule for the power source, including the two spatial
endpoints. -/
theorem ResolverTimeFromJointUTData.powerSource_hasDerivAt
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => resolverPowerSource p u s x)
      (resolverPowerSourceTimeDeriv p u ut t x) t := by
  have hpow := (H.hasTimeDeriv t ht x hx).rpow_const (p := p.γ)
    (Or.inl (ne_of_gt (H.positive t ht x hx)))
  have hmul := hpow.const_mul p.ν
  refine hmul.congr_deriv ?_
  simp [resolverPowerSourceTimeDeriv]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A jointly continuous family on a compact time-space box has cosine
coefficients bounded uniformly in both time and mode. -/
 theorem exists_uniform_cosineCoeff_bound_on_timeIcc
    {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ C, ∀ t ∈ Set.Icc a b, ∀ k : ℕ, |cosineCoeffs (f t) k| ≤ C := by
  classical
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hfK : ContinuousOn (Function.uncurry f) K := hf
  obtain ⟨B, hB⟩ := hKcompact.bddAbove_image hfK.norm
  let B' : ℝ := max B 0
  have hB'nn : 0 ≤ B' := le_max_right B 0
  have hfb : ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |f t x| ≤ B' := by
    intro t ht x hx
    have hmem : (t, x) ∈ K := Set.mem_prod.mpr ⟨ht, hx⟩
    have hraw : ‖Function.uncurry f (t, x)‖ ≤ B :=
      hB (Set.mem_image_of_mem _ hmem)
    simpa [K, B', Function.uncurry, Real.norm_eq_abs] using
      hraw.trans (le_max_left B 0)
  refine ⟨2 * B', ?_⟩
  intro t ht k
  have hsec : ContinuousOn (f t) (Set.Icc (0 : ℝ) 1) := by
    exact hfK.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => Set.mem_prod.mpr ⟨ht, hx⟩)
  exact cosineCoeffs_abs_le_of_continuous_bounded hsec hB'nn
    (fun x hx => hfb t ht x hx) k
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Local time differentiation of every power-source cosine coefficient. -/
theorem ResolverTimeFromJointUTData.powerSourceCoeff_hasDerivAt
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (k : ℕ) :
    HasDerivAt (fun s : ℝ => resolverPowerSourceCoeff p u s k)
      (resolverPowerSourceTimeDerivCoeff p u ut t k) t := by
  let δ : ℝ := min t (T - t) / 2
  have ht0 : 0 < t := ht.1
  have htT : 0 < T - t := sub_pos.mpr ht.2
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδt : δ ≤ t / 2 := by
    dsimp [δ]
    gcongr
    exact min_le_left _ _
  have hδT : δ ≤ (T - t) / 2 := by
    dsimp [δ]
    gcongr
    exact min_le_right _ _
  have hball : Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith
  have hslab : Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
    intro s hs
    have hlo : 0 < t - δ := by linarith [hδt, ht0]
    have hhi : t + δ < T := by linarith [hδT, ht.2]
    exact ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩
  have hf_int : ∀ᶠ s in 𝓝 t,
      IntervalIntegrable (resolverPowerSource p u s) volume (0 : ℝ) 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hsec : ContinuousOn (resolverPowerSource p u s)
        (Set.Icc (0 : ℝ) 1) := by
      exact H.powerSource_jointContinuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => Set.mem_prod.mpr ⟨hs, hx⟩)
    exact (hsec.mono (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable
  have hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun r : ℝ => resolverPowerSource p u r x)
        (resolverPowerSourceTimeDeriv p u ut s x) s := by
    intro x hx s hs
    exact H.powerSource_hasDerivAt (hball hs) (Set.Ioo_subset_Icc_self hx)
  have hcont : ContinuousOn
      (Function.uncurry (resolverPowerSourceTimeDeriv p u ut))
      (Set.Icc (t - δ) (t + δ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    H.powerSourceTimeDeriv_jointContinuousOn.mono (fun q hq =>
      Set.mem_prod.mpr ⟨hslab (Set.mem_prod.mp hq).1, (Set.mem_prod.mp hq).2⟩)
  exact cosineCoeffs_hasDerivAt_of_smooth_param
    (f := resolverPowerSource p u)
    (f' := resolverPowerSourceTimeDeriv p u ut)
    (τ := t) (δ := δ) (n := k) hδ hf_int hdiff hcont
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Each derivative coefficient is continuous on the whole positive-time
interval.  The proof is local on compact positive windows. -/
theorem ResolverTimeFromJointUTData.powerSourceTimeDerivCoeff_continuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (k : ℕ) :
    ContinuousOn (fun t : ℝ => resolverPowerSourceTimeDerivCoeff p u ut t k)
      (Set.Ioo (0 : ℝ) T) := by
  rw [isOpen_Ioo.continuousOn_iff]
  intro t ht
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hsub : Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact ⟨⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hbT⟩, hx⟩
  have hclosed := cosineCoeffs_continuousOn_of_jointContinuousOn_Icc
    (f := resolverPowerSourceTimeDeriv p u ut) (c := a) (T := b) k
    (H.powerSourceTimeDeriv_jointContinuousOn.mono hsub)
  have hnhds : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds hat htb
  exact hclosed.continuousAt hnhds
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform coefficient bounds on any compact positive time window. -/
theorem ResolverTimeFromJointUTData.exists_powerSourceCoeff_bounds_on_Icc
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {a b : ℝ} (ha : 0 < a) (hb : b < T) :
    ∃ A D,
      (∀ t ∈ Set.Icc a b, ∀ k : ℕ,
        |resolverPowerSourceCoeff p u t k| ≤ A) ∧
      (∀ t ∈ Set.Icc a b, ∀ k : ℕ,
        |resolverPowerSourceTimeDerivCoeff p u ut t k| ≤ D) := by
  have hsub : Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩, hx⟩
  obtain ⟨A, hA⟩ := exists_uniform_cosineCoeff_bound_on_timeIcc
    (f := resolverPowerSource p u)
    (H.powerSource_jointContinuousOn.mono hsub)
  obtain ⟨D, hD⟩ := exists_uniform_cosineCoeff_bound_on_timeIcc
    (f := resolverPowerSourceTimeDeriv p u ut)
    (H.powerSourceTimeDeriv_jointContinuousOn.mono hsub)
  exact ⟨A, D, hA, hD⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual lifted elliptic resolver has the derivative represented by the
weighted cosine series of `ν γ u^(γ-1) ut`, at every closed-space point. -/
theorem ResolverTimeFromJointUTData.coupledChemical_lift_hasDerivAt
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) x)
      (resolverTimeDerivFromJointUT p u ut t x) t := by
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  let I : Set ℝ := Set.Ioo a b
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have htI : t ∈ I := ⟨hat, htb⟩
  obtain ⟨A, D, hA, hD⟩ :=
    H.exists_powerSourceCoeff_bounds_on_Icc (p := p) ha hbT
  have hcoeff : ∀ k s, s ∈ I →
      HasDerivAt (fun r : ℝ => resolverPowerSourceCoeff p u r k)
        (resolverPowerSourceTimeDerivCoeff p u ut s k) s := by
    intro k s hs
    have hsGlobal : s ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ha hs.1.le, lt_of_le_of_lt hs.2.le hbT⟩
    exact H.powerSourceCoeff_hasDerivAt hsGlobal k
  have hseries : HasDerivAt
      (fun s : ℝ => ∑' k : ℕ, resolverPowerSourceCoeff p u s k *
        intervalNeumannResolverWeight p k * cosineMode k x)
      (resolverTimeDerivFromJointUT p u ut t x) t := by
    simpa [resolverTimeDerivFromJointUT] using
      (resolverWeightedCosineSeries_hasDerivAt_of_local_uniform
        p (I := I) (a := resolverPowerSourceCoeff p u)
        (adot := resolverPowerSourceTimeDerivCoeff p u ut)
        (A := A) (D := D)
        (by simpa [I] using isOpen_Ioo)
        (by simpa [I] using isPreconnected_Ioo)
        hcoeff
        (fun s hs k => hA s ⟨hs.1.le, hs.2.le⟩ k)
        (fun s hs k => hD s ⟨hs.1.le, hs.2.le⟩ k)
        htI x)
  have hfun :
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) x) =
      (fun s : ℝ => ∑' k : ℕ, resolverPowerSourceCoeff p u s k *
        intervalNeumannResolverWeight p k * cosineMode k x) := by
    funext s
    exact coupledChemicalConcentration_lift_eq_resolverPowerSeries p u s hx
  rw [hfun]
  exact hseries
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On each compact positive time window, the resolver time-derivative
representative is jointly continuous up to the spatial endpoints. -/
theorem ResolverTimeFromJointUTData.resolverTimeDeriv_continuousOn_timeIcc
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {a b : ℝ} (ha : 0 < a) (hb : b < T) :
    ContinuousOn (Function.uncurry (resolverTimeDerivFromJointUT p u ut))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨A, D, hA, hD⟩ :=
    H.exists_powerSourceCoeff_bounds_on_Icc (p := p) ha hb
  have htimeSub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T := by
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hcont : ∀ k, ContinuousOn
      (fun t : ℝ => resolverPowerSourceTimeDerivCoeff p u ut t k)
      (Set.Icc a b) := fun k =>
    (H.powerSourceTimeDerivCoeff_continuousOn (p := p) k).mono htimeSub
  exact (resolverWeightedCosineSeries_continuousOn_prod_Icc
            p (I := Set.Icc a b)
            (a := resolverPowerSourceTimeDerivCoeff p u ut) (A := D)
            hcont hD)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global positive-time joint continuity of the explicit resolver derivative.
Only local compact bounds are used; no bound near time zero or the horizon is
assumed. -/
theorem ResolverTimeFromJointUTData.resolverTimeDeriv_jointContinuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn (Function.uncurry (resolverTimeDerivFromJointUT p u ut))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1
  change ContinuousOn (Function.uncurry (resolverTimeDerivFromJointUT p u ut)) S
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  let N : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.univ
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hlocal := H.resolverTimeDeriv_continuousOn_timeIcc
    (p := p) ha hbT
  have hqLocal : (t, x) ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨hat.le, htb.le⟩, hx⟩
  have hNnhds : N ∈ 𝓝 (t, x) := by
    exact (isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨hat, htb⟩, Set.mem_univ x⟩
  have hmem : S ∩ N ∈ nhdsWithin (t, x) S :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hNnhds)
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  have hsub : S ∩ N ⊆ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, y⟩ ⟨⟨hs, hy⟩, ⟨hsN, _⟩⟩
    exact ⟨⟨hsN.1.le, hsN.2.le⟩, hy⟩
  exact (hlocal (t, x) hqLocal).mono hsub
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Derivative-value form of the closed-space resolver differentiation
theorem. -/
theorem ResolverTimeFromJointUTData.coupledChemical_lift_timeDeriv_eq
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv
        (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) x) t =
      resolverTimeDerivFromJointUT p u ut t x :=
  (H.coupledChemical_lift_hasDerivAt (p := p) ht hx).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the literal `deriv` field of the actual elliptic
resolver on `Ioo 0 T × Icc 0 1`. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeDeriv_jointContinuousOn_closed
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine H.resolverTimeDeriv_jointContinuousOn (p := p) |>.congr ?_
  intro q hq
  obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
  simpa [Function.uncurry] using
    (H.coupledChemical_lift_timeDeriv_eq (p := p) ht hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Open-space restriction of the preceding closed-slab theorem. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeDeriv_jointContinuousOn_interior
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) :=
  (H.coupledChemical_timeDeriv_jointContinuousOn_closed (p := p)).mono
    (Set.prod_mono_right Set.Ioo_subset_Icc_self)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Genuine time derivative of the subtype-valued resolver slice at every
closed-space point. -/
theorem ResolverTimeFromJointUTData.coupledChemical_hasDerivAt_time
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => coupledChemicalConcentration p u s X)
      (resolverTimeDerivFromJointUT p u ut t X.1) t := by
  have h := H.coupledChemical_lift_hasDerivAt (p := p) ht X.2
  have hfun :
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) X.1) =
      (fun s : ℝ => coupledChemicalConcentration p u s X) := by
    funext s
    simp [intervalDomainLift]
  rw [hfun] at h
  exact h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Time differentiability of the actual resolver at every closed-space
point. -/
theorem ResolverTimeFromJointUTData.coupledChemical_differentiableAt_time
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    DifferentiableAt ℝ (fun s : ℝ => coupledChemicalConcentration p u s X) t :=
  (H.coupledChemical_hasDerivAt_time (p := p) X ht).differentiableAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For every fixed closed-space point, the actual resolver time derivative is
continuous on the full positive-time interval. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeDeriv_continuousOn_fixed_x
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) :
    ContinuousOn
      (fun t : ℝ => deriv
        (fun s : ℝ => coupledChemicalConcentration p u s X) t)
      (Set.Ioo (0 : ℝ) T) := by
  have hline : ContinuousOn
      (fun t : ℝ => deriv
        (fun s : ℝ =>
          intervalDomainLift (coupledChemicalConcentration p u s) X.1) t)
      (Set.Ioo (0 : ℝ) T) := by
    exact (H.coupledChemical_timeDeriv_jointContinuousOn_closed (p := p)).comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => Set.mem_prod.mpr ⟨ht, X.2⟩)
  have hfun :
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) X.1) =
      (fun s : ℝ => coupledChemicalConcentration p u s X) := by
    funext s
    simp [intervalDomainLift]
  rw [hfun] at hline
  exact hline
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The complete `v`-side time-slice field consumed by classical regularity. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeSlices
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) :
    (∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s : ℝ => coupledChemicalConcentration p u s X) t) ∧
    ContinuousOn
      (fun t : ℝ => deriv
        (fun s : ℝ => coupledChemicalConcentration p u s X) t)
      (Set.Ioo (0 : ℝ) T) :=
  ⟨fun _ ht => H.coupledChemical_differentiableAt_time (p := p) X ht,
    H.coupledChemical_timeDeriv_continuousOn_fixed_x (p := p) X⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- One-shot package of exactly the three `v`-side time-regularity outputs:
time slices at every closed-space point, open-slab joint continuity, and
closed-slab joint continuity. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeRegularity
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    (∀ X : intervalDomainPoint,
      (∀ t ∈ Set.Ioo (0 : ℝ) T,
        DifferentiableAt ℝ
          (fun s : ℝ => coupledChemicalConcentration p u s X) t) ∧
      ContinuousOn
        (fun t : ℝ => deriv
          (fun s : ℝ => coupledChemicalConcentration p u s X) t)
        (Set.Ioo (0 : ℝ) T)) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
  ⟨fun X => H.coupledChemical_timeSlices (p := p) X,
    H.coupledChemical_timeDeriv_jointContinuousOn_interior (p := p),
    H.coupledChemical_timeDeriv_jointContinuousOn_closed (p := p)⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_abs_le_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Initial trace of the faithful general-m mild fixed point. -/
theorem conjugateMildSolutionDataM_initialTrace
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀_cont : Continuous u₀)
    (D : ConjugateMildSolutionDataM p u₀) :
    InitialTrace intervalDomainM u₀ D.u := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    intervalConjugateDuhamelMapM_initialApproach p hu₀_cont D
      (ε / 2) (by linarith)
  refine ⟨min δ₀ D.T, lt_min hδ₀ D.hT, ?_⟩
  intro t ht htδ
  have htδ₀ : t < δ₀ := lt_of_lt_of_le htδ (min_le_left _ _)
  have htT : t ≤ D.T := (le_of_lt htδ).trans (min_le_right _ _)
  change Chemotaxis.IntervalDomain.intervalDomainSupNorm
    (fun x ↦ D.u t x - u₀ x) < ε
  unfold Chemotaxis.IntervalDomain.intervalDomainSupNorm
  have hpt : ∀ x : intervalDomainPoint, |D.u t x - u₀ x| < ε / 2 := by
    intro x
    rw [D.hmild t ht htT x]
    exact hsmall t ht htδ₀ x
  have : Nonempty intervalDomainPoint :=
    ⟨⟨0, by constructor <;> norm_num⟩⟩
  have hle : sSup (Set.range (fun x : intervalDomainPoint ↦ |D.u t x - u₀ x|)) ≤
      ε / 2 := by
    apply csSup_le (Set.range_nonempty _)
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (hpt x).le
  linarith
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The lifted faithful mild solution is jointly continuous on the whole
strict-positive-time physical slab, including both spatial endpoints. -/
theorem conjugateMildM_jointValue_u
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦ intervalDomainLift (D.u t) x))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  apply jointContinuousOn_Ioo_of_timeSlices_and_positiveStripHolder
    (theta := (1 : ℝ) / 2) (by norm_num)
  · intro x hx
    have htime := conjugateMildM_timeSlice_continuousOn_Ioc
      D hu0_bound hu0_meas ⟨x, hx⟩
    have htime_open := htime.mono (by
      intro t (ht : t ∈ Set.Ioo (0 : ℝ) D.T)
      exact ⟨ht.1, ht.2.le⟩)
    simpa [intervalDomainLift, hx] using htime_open
  · intro tau htau
    obtain ⟨K, hK, hholder⟩ := conjugateMildM_positiveTime_holder
      D hu0_bound hu0_meas
        (θ := (1 : ℝ) / 2) (τ := tau)
        (by norm_num) (by norm_num) htau
    refine ⟨K, hK, ?_⟩
    intro t ht x hx y hy
    simpa [intervalDomainLift, hx, hy] using
      hholder t ht ⟨x, hx⟩ ⟨y, hy⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Historical left-endpoint Hamilton inequality, obtained by discarding the
nonnegative linear reaction from the sharper growth estimate. -/
theorem hbdry_left_M_slopeConst_of_chemDiv_limit
    {p : CM2Params} {T s M gchem : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs0 : 0 < s) (hsT : s < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u s x ≤ M)
    (hargmin : intervalDomainLift (u s) 0 =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1))
    (hchem_lim : Tendsto (boundaryChemDivMReal p (u s) (v s))
      (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1))
      (nhds (intervalDomainLift (u s) 0 * gchem)))
    (hgchem : |gchem| ≤ M ^ (p.m - 1) *
      Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β (p.ν * M ^ p.γ)) :
    -generalMMinSlopeConst p M *
        sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
      deriv (fun r => intervalDomainLift (u r) 0) s := by
  have hgrowth := hbdry_left_M_of_chemDiv_limit hm hsol hs0 hsT hM
    hu_le hargmin hchem_lim hgchem
  have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmin_nonneg : 0 ≤
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) := by
    rw [← hargmin]
    simpa [intervalDomainLift] using
      (hsol.u_pos_prime (x := (⟨0, h0Icc⟩ : intervalDomainPoint)) hs0 hsT).le
  unfold generalMMinGrowthRate at hgrowth
  nlinarith [mul_nonneg p.ha hmin_nonneg]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The left endpoint bound with its faithful limit producer discharged. -/
theorem hbdry_left_M_of_classicalSolution
    {p : CM2Params} {T s M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs0 : 0 < s) (hsT : s < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u s x ≤ M)
    (hargmin : intervalDomainLift (u s) 0 =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1)) :
    -generalMMinSlopeConst p M *
        sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
      deriv (fun r => intervalDomainLift (u r) 0) s := by
  obtain ⟨g, hg, hlim⟩ :=
    boundaryChemDivM_left_limit_factor hm hsol hs0 hsT hM hu_le
  exact hbdry_left_M_slopeConst_of_chemDiv_limit
    hm hsol hs0 hsT hM hu_le hargmin hlim hg
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Historical right-endpoint Hamilton inequality, obtained by discarding the
nonnegative linear reaction from the sharper growth estimate. -/
theorem hbdry_right_M_slopeConst_of_chemDiv_limit
    {p : CM2Params} {T s M gchem : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs0 : 0 < s) (hsT : s < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u s x ≤ M)
    (hargmin : intervalDomainLift (u s) 1 =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1))
    (hchem_lim : Tendsto (boundaryChemDivMReal p (u s) (v s))
      (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1))
      (nhds (intervalDomainLift (u s) 1 * gchem)))
    (hgchem : |gchem| ≤ M ^ (p.m - 1) *
      Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β (p.ν * M ^ p.γ)) :
    -generalMMinSlopeConst p M *
        sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
      deriv (fun r => intervalDomainLift (u r) 1) s := by
  have hgrowth := hbdry_right_M_of_chemDiv_limit hm hsol hs0 hsT hM
    hu_le hargmin hchem_lim hgchem
  have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmin_nonneg : 0 ≤
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) := by
    rw [← hargmin]
    simpa [intervalDomainLift] using
      (hsol.u_pos_prime (x := (⟨1, h1Icc⟩ : intervalDomainPoint)) hs0 hsT).le
  unfold generalMMinGrowthRate at hgrowth
  nlinarith [mul_nonneg p.ha hmin_nonneg]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The right endpoint bound with its faithful limit producer discharged. -/
theorem hbdry_right_M_of_classicalSolution
    {p : CM2Params} {T s M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs0 : 0 < s) (hsT : s < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u s x ≤ M)
    (hargmin : intervalDomainLift (u s) 1 =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1)) :
    -generalMMinSlopeConst p M *
        sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
      deriv (fun r => intervalDomainLift (u r) 1) s := by
  obtain ⟨g, hg, hlim⟩ :=
    boundaryChemDivM_right_limit_factor hm hsol hs0 hsT hM hu_le
  exact hbdry_right_M_slopeConst_of_chemDiv_limit
    hm hsol hs0 hsT hM hu_le hargmin hlim hg
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint (cosineCoeffs_continuousOn_of_jointContinuousOn_Icc)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff intervalNeumannResolverWeight)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical elliptic power source attached to the faithful mild solution
is jointly continuous on the strict-positive-time closed spatial slab. -/
theorem conjugateMildM_resolverPowerSource_jointContinuousOn
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦
          p.ν * intervalDomainLift (D.u t) x ^ p.γ))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hu := conjugateMildM_jointValue_u D hu0_bound hu0_meas
  exact continuousOn_const.mul
    (hu.rpow_const (fun _ _ => Or.inr p.hγ.le))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every canonical resolver source coefficient is continuous throughout the
faithful solution's strict-positive-time interval. -/
theorem conjugateMildM_resolverSourceCoeff_continuousOn_Ioo
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1))
    (k : ℕ) :
    ContinuousOn
      (fun s : ℝ => (intervalNeumannResolverSourceCoeff p (D.u s) k).re)
      (Set.Ioo (0 : ℝ) D.T) := by
  have hsource := conjugateMildM_resolverPowerSource_jointContinuousOn
    D hu0_bound hu0_meas
  intro s hs
  let a : ℝ := s / 2
  let b : ℝ := (s + D.T) / 2
  have ha : 0 < a := by
    dsimp [a]
    linarith [hs.1]
  have hbT : b < D.T := by
    dsimp [b]
    linarith [hs.2]
  have has : a < s := by
    dsimp [a]
    linarith [hs.1]
  have hsb : s < b := by
    dsimp [b]
    linarith [hs.2]
  have hsab : s ∈ Set.Icc a b := ⟨has.le, hsb.le⟩
  have hsub :
      Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro q hq
    obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
    exact Set.mem_prod.mpr
      ⟨⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩, hx⟩
  have hcoeffCos : ContinuousOn
      (fun r : ℝ => cosineCoeffs
        (fun x : ℝ => p.ν * intervalDomainLift (D.u r) x ^ p.γ) k)
      (Set.Icc a b) :=
    cosineCoeffs_continuousOn_of_jointContinuousOn_Icc
      (f := fun r x => p.ν * intervalDomainLift (D.u r) x ^ p.γ)
      (c := a) (T := b) k (hsource.mono hsub)
  have hcoeff : ContinuousOn
      (fun r : ℝ => (intervalNeumannResolverSourceCoeff p (D.u r) k).re)
      (Set.Icc a b) := by
    simpa [intervalNeumannResolverSourceCoeff, cosineCoeffs,
      Complex.ofReal_re] using hcoeffCos
  have hlocal : Set.Ioo a b ∈ 𝓝 s := Ioo_mem_nhds has hsb
  have hnh : Set.Icc a b ∈ 𝓝[Set.Ioo (0 : ℝ) D.T] s := by
    have hinter : Set.Ioo (0 : ℝ) D.T ∩ Set.Ioo a b ∈
        𝓝[Set.Ioo (0 : ℝ) D.T] s :=
      inter_mem_nhdsWithin _ hlocal
    exact mem_of_superset hinter (by
      intro y hy
      exact ⟨hy.2.1.le, hy.2.2.le⟩)
  exact (hcoeff.continuousWithinAt hsab).mono_of_mem_nhdsWithin hnh
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical resolver source modes have one uniform bound on the whole
strict-positive-time interval. -/
theorem conjugateMildM_resolverSourceCoeff_uniform_bound
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ∀ s ∈ Set.Ioo (0 : ℝ) D.T, ∀ k,
      |(intervalNeumannResolverSourceCoeff p (D.u s) k).re| ≤
        2 * (p.ν * D.M ^ p.γ) := by
  have hsource := conjugateMildM_resolverPowerSource_jointContinuousOn
    D hu0_bound hu0_meas
  intro s hs k
  have hsec : ContinuousOn
      (fun x : ℝ => p.ν * intervalDomainLift (D.u s) x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) := by
    have hmaps : Set.MapsTo (fun x : ℝ => ((s, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1)
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun x hx => Set.mem_prod.mpr ⟨hs, hx⟩
    have hcomp := hsource.comp
      (continuousOn_const.prodMk continuousOn_id) hmaps
    exact hcomp
  have hBnn : 0 ≤ p.ν * D.M ^ p.γ :=
    mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _)
  have hsrcBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |p.ν * intervalDomainLift (D.u s) x ^ p.γ| ≤
        p.ν * D.M ^ p.γ := by
    intro x hx
    have hpos : 0 < intervalDomainLift (D.u s) x := by
      simp only [intervalDomainLift, dif_pos hx]
      exact D.hc.trans_le (D.hfloor s hs.1 hs.2.le ⟨x, hx⟩)
    have hubAbs : |intervalDomainLift (D.u s) x| ≤ D.M := by
      simpa [intervalDomainLift, hx] using
        D.hbound s hs.1 hs.2.le ⟨x, hx⟩
    have hub : intervalDomainLift (D.u s) x ≤ D.M := by
      simpa [abs_of_pos hpos] using hubAbs
    have hpow : intervalDomainLift (D.u s) x ^ p.γ ≤ D.M ^ p.γ :=
      Real.rpow_le_rpow hpos.le hub p.hγ.le
    rw [abs_mul, abs_of_pos p.hν,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact mul_le_mul_of_nonneg_left hpow p.hν.le
  have hcos := cosineCoeffs_abs_le_of_continuous_bounded
    hsec hBnn hsrcBound k
  simpa [intervalNeumannResolverSourceCoeff, cosineCoeffs,
    Complex.ofReal_re] using hcos
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual elliptically coupled chemical concentration is jointly
continuous on the strict-positive-time closed spatial slab. -/
theorem conjugateMildM_jointValue_v
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦
          intervalDomainLift (coupledChemicalConcentration p D.u t) x))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hseries := resolverWeightedCosineSeries_continuousOn_prod_Icc
    p
    (a := fun s k => (intervalNeumannResolverSourceCoeff p (D.u s) k).re)
    (A := 2 * (p.ν * D.M ^ p.γ))
    (fun k => conjugateMildM_resolverSourceCoeff_continuousOn_Ioo
      D hu0_bound hu0_meas k)
    (conjugateMildM_resolverSourceCoeff_uniform_bound
      D hu0_bound hu0_meas)
  refine hseries.congr (fun q hq => ?_)
  obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
  have hphysical :=
    Chemotaxis.Paper2.RegularityFromSpectrum.mildChemicalConcentration_eq_sourceWeight_series
      p D.u q.1 ⟨q.2, hx⟩
  simpa [Function.uncurry, intervalDomainLift, hx,
    coupledChemicalConcentration,
    Chemotaxis.IntervalMildToClassical.mildChemicalConcentration] using
      hphysical
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful mild solution and its actual elliptic resolver discharge
exactly the two halves of `IntervalClassicalRegularityAtoms.jointValue`. -/
theorem conjugateMildM_coupled_jointValue
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (D.u t) x))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            intervalDomainLift (coupledChemicalConcentration p D.u t) x))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
  ⟨conjugateMildM_jointValue_u D hu0_bound hu0_meas,
    conjugateMildM_jointValue_v D hu0_bound hu0_meas⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem abs_lift_le_supNorm_M
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u t) y| ≤ intervalDomainSupNorm (u t) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u t x|)) := by
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hBx := hB ⟨x.1, x.2, rfl⟩
    have hlift : intervalDomainLift (u t) x.1 = u t x :=
      intervalDomainLift_coe_apply (u t) x
    simpa only [hlift] using hBx
  have hle : |u t ⟨y, hy⟩| ≤ intervalDomainSupNorm (u t) :=
    le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
  simpa [intervalDomainLift, hy] using hle
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Hamilton persistence from the regularity conjuncts of a faithful
general-`m` classical solution. -/
theorem solution_minPersist_M_of_conjuncts
    {p : CM2Params} {T a b Kp : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha0 : 0 < a) (hbT : b < T) (hab : a ≤ b)
    (hbound : ∀ s ∈ Set.Icc a b, ∀ ys ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u s) ys =
          sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
        -Kp * sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
          deriv (fun r => intervalDomainLift (u r) ys) s) :
    ∀ t ∈ Set.Icc a b, ∀ x : intervalDomainPoint,
      sInf (intervalDomainLift (u a) '' Set.Icc (0 : ℝ) 1) *
          Real.exp (-Kp * (t - a)) ≤ u t x := by
  have _ := hab
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T := fun s hs =>
    ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hbT⟩
  have hsubprod : Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono hsub (le_refl _)
  obtain ⟨_, h4, _, _, _, h8, h9⟩ := hsol.regularity
  have hF : ContinuousOn
      (Function.uncurry (fun t y => intervalDomainLift (u t) y))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := h9.1.mono hsubprod
  have hdF_cont : ContinuousOn
      (Function.uncurry
        (fun s y => deriv (fun r => intervalDomainLift (u r) y) s))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := h8.1.mono hsubprod
  have hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => intervalDomainLift (u r) y) (Set.Icc a b) := by
    intro y hy
    have hmaps : Set.MapsTo (fun r => (r, y)) (Set.Icc a b)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := fun w hw => ⟨hw, hy⟩
    exact hF.comp (Continuous.continuousOn (by fun_prop)) hmaps
  have hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r => intervalDomainLift (u r) y)
        (deriv (fun r => intervalDomainLift (u r) y) s) s := by
    intro y hy s hs
    have hsInt : s ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ha0 hs.1.le, lt_of_lt_of_le hs.2 hbT.le⟩
    have hfun : (fun r => intervalDomainLift (u r) y) =
        fun r => u r ⟨y, hy⟩ := by
      funext r
      rw [intervalDomainLift, dif_pos hy]
    rw [hfun]
    obtain ⟨⟨hdU, _⟩, _, _⟩ := h4 ⟨y, hy⟩ s hsInt
    exact hdU.hasDerivAt
  exact Chemotaxis.MinPersistenceAtoms.solution_minPersist_core
    hF hslice_cont hslice_diff hdF_cont hbound
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The spatial minimum of a faithful classical solution is positive at every
positive interior time. -/
theorem sliceMin_M_pos_of_solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 < sInf (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1) := by
  have hslice_cont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) := by
    obtain ⟨_, _, _, _, h7, _, _⟩ := hsol.regularity
    exact (h7 t ⟨ht0, htT⟩).1.1.continuousOn
  have himg : IsCompact
      (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice_cont
  have hne : (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨intervalDomainLift (u t) 0,
      Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x0, hx0_mem, hx0_eq⟩ := himg.sInf_mem hne
  rw [← hx0_eq, intervalDomainLift, dif_pos hx0_mem]
  exact hsol.u_pos_prime ht0 htT
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A bounded faithful general-`m` solution with `m ≥ 1` has a uniform positive
floor on the terminal half of every finite horizon. -/
theorem minimumPersistenceM_of_bounded
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hbdd : IsPaper2BoundedBefore intervalDomainM T u) :
    ∃ c : ℝ, 0 < c ∧
      ∀ t, T / 2 ≤ t → t < T → ∀ x : intervalDomainPoint, c ≤ u t x := by
  obtain ⟨B, hB⟩ := hbdd
  let M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hSup : ∀ s ∈ Set.Ico (T / 2 / 2) T, ∀ y,
      |intervalDomainLift (u s) y| ≤ M := by
    intro s hs y
    have hquarter : 0 < T / 2 / 2 :=
      div_pos (div_pos hsol.T_pos (by norm_num)) (by norm_num)
    have hs0 : 0 < s := lt_of_lt_of_le hquarter hs.1
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · have habs := abs_lift_le_supNorm_M hsol ⟨hs0, hs.2⟩ hy
      exact (habs.trans (hB s hs0 hs.2)).trans (le_max_left _ _)
    · simp [intervalDomainLift, hy, hM]
  have hbound : ∀ s ∈ Set.Ico (T / 2 / 2) T,
      ∀ ys ∈ Set.Icc (0 : ℝ) 1,
        intervalDomainLift (u s) ys =
            sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
          -generalMMinSlopeConst p M *
              sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
            deriv (fun r => intervalDomainLift (u r) ys) s := by
    intro s hs ys hys harg
    have hquarter : 0 < T / 2 / 2 :=
      div_pos (div_pos hsol.T_pos (by norm_num)) (by norm_num)
    have hs0 : 0 < s := lt_of_lt_of_le hquarter hs.1
    have hu_le : ∀ x : intervalDomainPoint, u s x ≤ M := by
      intro x
      have hx := hSup s hs x.1
      have hx' : |u s x| ≤ M := by
        simpa [intervalDomainLift, x.property] using hx
      exact (le_abs_self _).trans hx'
    rcases eq_or_lt_of_le hys.1 with hy0 | hy0
    · subst ys
      exact hbdry_left_M_of_classicalSolution
        hm hsol hs0 hs.2 hM hu_le harg
    · rcases eq_or_lt_of_le hys.2 with hy1 | hy1
      · subst ys
        exact hbdry_right_M_of_classicalSolution
          hm hsol hs0 hs.2 hM hu_le harg
      · exact hbound_interior_M_allChi
          hm hsol hs0 hs.2 hM (hSup s hs) ⟨hy0, hy1⟩ harg
  let Kp : ℝ := generalMMinSlopeConst p M
  have hKp : 0 ≤ Kp := by
    dsimp [Kp, generalMMinSlopeConst]
    exact add_nonneg
      (mul_nonneg (abs_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hM _)
          (Chemotaxis.MinPersistenceAtoms.fluxCoeffConst_nonneg p.hβ
            (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))))
      (mul_nonneg p.hb (Real.rpow_nonneg hM _))
  let a : ℝ := T / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [hsol.T_pos]
  have haT : a < T := by dsimp [a]; linarith [hsol.T_pos]
  let m0 : ℝ :=
    sInf (intervalDomainLift (u a) '' Set.Icc (0 : ℝ) 1)
  have hm0 : 0 < m0 := sliceMin_M_pos_of_solution hsol ha0 haT
  refine ⟨m0 * Real.exp (-Kp * (T - a)), by positivity, ?_⟩
  intro t hta htT x
  have hpersist := solution_minPersist_M_of_conjuncts
    (a := a) (b := t) (Kp := Kp) hsol ha0 htT hta
    (fun s hs ys hys harg =>
      hbound s ⟨by
          have hquarter_le_half : T / 2 / 2 ≤ T / 2 := by
            linarith [hsol.T_pos]
          exact hquarter_le_half.trans (by simpa [a] using hs.1),
        lt_of_le_of_lt hs.2 htT⟩
        ys hys harg)
    t (Set.right_mem_Icc.mpr hta) x
  have hexp : Real.exp (-Kp * (T - a)) ≤
      Real.exp (-Kp * (t - a)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hKp]
  calc
    m0 * Real.exp (-Kp * (T - a)) ≤
        m0 * Real.exp (-Kp * (t - a)) :=
      mul_le_mul_of_nonneg_left hexp hm0.le
    _ ≤ u t x := hpersist
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.PDE (intervalNeumannResolverCoeff intervalNeumannResolverR)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration sourceCoeffQuadraticDecay_of_closedC2_neumann_slice)
open Chemotaxis.IntervalResolverSpatialC2 (resolverR_contDiffOn_Icc resolverR_summability)
open Chemotaxis.IntervalCosineSliceRegularity (intervalDomainCosineSlice_contDiffOn_Ioo intervalDomainCosineSlice_neumann_limit_left
  intervalDomainCosineSlice_neumann_limit_right)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On the physical closed interval, the zero-extended elliptic resolver agrees
with its global cosine-series representative. -/
theorem intervalDomainLift_resolverR_eq_cosineSeries_on_Icc
    (p : CM2Params) (u : intervalDomainPoint → ℝ) :
    Set.EqOn
      (intervalDomainLift (intervalNeumannResolverR p u))
      (fun x : ℝ ↦ ∑' k : ℕ,
        (intervalNeumannResolverCoeff p u k).re * cosineMode k x)
      (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  simp only [intervalDomainLift, dif_pos hx,
    Chemotaxis.IntervalResolverGradientTransfer.resolverR_apply_eq, cosineMode]
end Chemotaxis.Paper2
end
end

section
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainLaplacian intervalDomainChemotaxisDivM
  intervalDomain intervalDomainM)
open Chemotaxis.IntervalDomainExistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful positive-strip Cauchy theory supplies exactly the overlap
interface needed by canonical continuation. -/
theorem intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    IntervalMClassicalSolutionOverlapUniqueAt p u₀ := by
  intro T₁ T₂ d₁ d₂ t ht0 htT x
  exact Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classicalSolution_overlap_unique
    hu₀ d₁.sol d₂.sol d₁.trace d₂.trace t ht0 htT x
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice chemFluxMLifted_continuousOn_Icc_of_pos_slice
  chemFluxMLifted_continuous_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Open-interval corollary of the endpoint-closed chemotaxis Hessian theorem. -/
theorem conjugateMildM_chemDuhamel_secondDeriv_continuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) y) x)
      (Set.Ioo (0 : ℝ) 1) :=
  (conjugateMildM_chemDuhamel_secondDeriv_continuousOn_Icc
    D hu₀ hu₀_meas ht htT).mono Set.Ioo_subset_Icc_self
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Open-interval corollary of the endpoint-closed reaction Hessian theorem. -/
theorem conjugateMildM_logisticDuhamel_secondDeriv_continuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x)
      (Set.Ioo (0 : ℝ) 1) :=
  (conjugateMildM_logisticDuhamel_secondDeriv_continuousOn_Icc
    D hu₀ hu₀_meas ht htT).mono Set.Ioo_subset_Icc_self
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every positive-time faithful mild slice has a genuine second spatial
derivative at each interior point. -/
theorem conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ deriv (intervalDomainLift (D.u t)) y)
      ((∫ z, deriv (fun y ↦ deriv
          (fun w ↦ intervalNeumannFullKernel t w z) y) x *
            intervalDomainLift u₀ z ∂(intervalMeasure 1))
        + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalConjugateKernelOperator (t - s)
              (chemFluxMLifted p (D.u s)) z) y) x)
        + ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) z) y) x)
      x := by
  let I : ℝ → ℝ := fun y ↦
    deriv (fun z ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y
  let Cleg : ℝ → ℝ := fun y ↦
    ∫ s in (0 : ℝ)..t, deriv
      (fun z ↦ intervalConjugateKernelOperator (t - s)
        (chemFluxMLifted p (D.u s)) z) y
  let Rleg : ℝ → ℝ := fun y ↦
    ∫ s in (0 : ℝ)..t, deriv
      (fun z ↦ intervalFullSemigroupOperator (t - s)
        (logisticLifted p (D.u s)) z) y
  let rhs : ℝ → ℝ := fun y ↦ I y + (-p.χ₀) * Cleg y + Rleg y
  have hinit :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
      ht hu₀_meas hu₀ x
  have hchem := conjugateMildM_chemDuhamel_deriv_hasDerivAt_interior
    D hu₀ hu₀_meas ht htT hx
  have hreact := conjugateMildM_logisticDuhamel_deriv_hasDerivAt_interior
    D hu₀ hu₀_meas ht htT hx
  have hrhs : HasDerivAt rhs
      ((∫ z, deriv (fun y ↦ deriv
          (fun w ↦ intervalNeumannFullKernel t w z) y) x *
            intervalDomainLift u₀ z ∂(intervalMeasure 1))
        + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalConjugateKernelOperator (t - s)
              (chemFluxMLifted p (D.u s)) z) y) x)
        + ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) z) y) x) x := by
    dsimp [rhs, I, Cleg, Rleg]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hreact
  have hev : (fun y ↦ deriv (intervalDomainLift (D.u t)) y) =ᶠ[nhds x] rhs := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hwhole := conjugateMildM_intervalDomainLift_hasDerivAt_interior
      D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        ht htT hy
    have hinit_first :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_fst
        ht hu₀_meas hu₀ y
    dsimp [rhs, I, Cleg, Rleg]
    rw [hwhole.deriv, hinit_first.deriv]
  exact hev.hasDerivAt_iff.mpr hrhs
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded) in
/-- The genuine second spatial derivative of every positive-time faithful
mild slice is continuous on the open physical interval. -/
theorem conjugateMildM_intervalDomainLift_secondDeriv_continuousOn_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ deriv (fun y ↦ deriv (intervalDomainLift (D.u t)) y) x)
      (Set.Ioo (0 : ℝ) 1) := by
  let I₂ : ℝ → ℝ := fun x ↦ deriv (fun y ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
  let C₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
    (fun z ↦ intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) y) x
  let R₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator (t - s)
      (logisticLifted p (D.u s)) z) y) x
  let rhs : ℝ → ℝ := fun x ↦ I₂ x + (-p.χ₀) * C₂ x + R₂ x
  have hu₀_int : Integrable (intervalDomainLift u₀) (intervalMeasure 1) :=
    Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound hu₀_meas hu₀
  have hinit : ContinuousOn I₂ (Set.Ioo (0 : ℝ) 1) := by
    exact
      (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
        ht hu₀_int hu₀).mono Set.Ioo_subset_Icc_self
  have hchem : ContinuousOn C₂ (Set.Ioo (0 : ℝ) 1) := by
    exact conjugateMildM_chemDuhamel_secondDeriv_continuousOn
      D hu₀ hu₀_meas ht htT
  have hreact : ContinuousOn R₂ (Set.Ioo (0 : ℝ) 1) := by
    exact conjugateMildM_logisticDuhamel_secondDeriv_continuousOn
      D hu₀ hu₀_meas ht htT
  have hrhs : ContinuousOn rhs (Set.Ioo (0 : ℝ) 1) := by
    dsimp [rhs]
    exact (hinit.add (continuousOn_const.mul hchem)).add hreact
  have heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun y ↦ deriv (intervalDomainLift (D.u t)) y) x = rhs x := by
    intro x hx
    have hwhole := conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
      D hu₀ hu₀_meas ht htT hx
    have hinit_deriv :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
        ht hu₀_meas hu₀ x
    dsimp [rhs, I₂, C₂, R₂]
    rw [hwhole.deriv, hinit_deriv.deriv]
  exact hrhs.congr (fun x hx ↦ heq x hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every positive-time faithful mild slice is spatially `C²` on the open
physical interval, with no regularity premise beyond the mild-solution data
and the original bounded measurable datum. -/
theorem conjugateMildM_intervalDomainLift_contDiffOn_two_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Ioo (0 : ℝ) 1) := by
  have hdiff : DifferentiableOn ℝ (intervalDomainLift (D.u t))
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact (conjugateMildM_intervalDomainLift_hasDerivAt_interior
      D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        ht htT hx).differentiableAt.differentiableWithinAt
  have hderiv_diff : DifferentiableOn ℝ
      (fun x ↦ deriv (intervalDomainLift (D.u t)) x)
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact (conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
      D hu₀ hu₀_meas ht htT hx).differentiableAt.differentiableWithinAt
  have hsecond_cont :=
    conjugateMildM_intervalDomainLift_secondDeriv_continuousOn_interior
      D hu₀ hu₀_meas ht htT
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hdiff, ?_, ?_⟩
  · norm_num
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hderiv_diff, ?_, ?_⟩
  · norm_num
  exact contDiffOn_zero.mpr hsecond_cont
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed spatial `C²` together with the endpoint ordinary-derivative values
required by the classical-regularity record. -/
theorem conjugateMildM_intervalDomainLift_closedC2_endpointDerivs
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (D.u t)) 0 = 0 ∧
      deriv (intervalDomainLift (D.u t)) 1 = 0 := by
  exact ⟨conjugateMildM_intervalDomainLift_contDiffOn_two_closed
      D hu₀ hu₀_meas ht htT,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_zero _,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_one _⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.PDE (intervalNeumannResolverCoeff intervalNeumannResolverR)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration sourceCoeffQuadraticDecay_of_closedC2_neumann_slice)
open Chemotaxis.IntervalResolverSpatialC2 (resolverR_contDiffOn_Icc resolverR_summability)
open Chemotaxis.IntervalCosineSliceRegularity (intervalDomainCosineSlice_contDiffOn_Ioo intervalDomainCosineSlice_neumann_limit_left
  intervalDomainCosineSlice_neumann_limit_right)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Interior spatial C2 regularity of the elliptically coupled chemical
concentration attached to every positive-time faithful mild slice. -/
theorem conjugateMildM_coupledChemical_contDiffOn_two_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (coupledChemicalConcentration p D.u t))
      (Set.Ioo (0 : ℝ) 1) := by
  change ContDiffOn ℝ 2
    (intervalDomainLift (intervalNeumannResolverR p (D.u t)))
    (Set.Ioo (0 : ℝ) 1)
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  exact intervalDomainCosineSlice_contDiffOn_Ioo
    (resolverR_summability hdecay)
    (intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Genuine one-sided homogeneous Neumann limits for the elliptically coupled
chemical concentration. -/
theorem conjugateMildM_coupledChemical_neumannLimits
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    Tendsto
        (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Tendsto
        (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  change Tendsto
        (deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Tendsto
        (deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  have hagree :=
    intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t)
  exact ⟨intervalDomainCosineSlice_neumann_limit_left
      (resolverR_summability hdecay) hagree,
    intervalDomainCosineSlice_neumann_limit_right
      (resolverR_summability hdecay) hagree⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed spatial C2 regularity and the ordinary endpoint derivative package
for the elliptically coupled chemical concentration.  The genuine boundary
content is supplied separately by `conjugateMildM_coupledChemical_neumannLimits`;
the two ordinary endpoint values use the repository's zero-extension
convention. -/
theorem conjugateMildM_coupledChemical_closedC2_endpointDerivs
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2
        (intervalDomainLift (coupledChemicalConcentration p D.u t))
        (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 0 = 0 ∧
      deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 1 = 0 := by
  change ContDiffOn ℝ 2
        (intervalDomainLift (intervalNeumannResolverR p (D.u t)))
        (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))) 0 = 0 ∧
      deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))) 1 = 0
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  refine ⟨(resolverR_contDiffOn_Icc hdecay).congr
      (intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t)),
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_zero _,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_one _⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful mild solution and its elliptic resolver jointly discharge the
interior spatial-C2 field of `IntervalClassicalRegularityAtoms`. -/
theorem conjugateMildM_coupled_interiorC2
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1)) :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T →
      ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Ioo (0 : ℝ) 1) ∧
        ContDiffOn ℝ 2
          (intervalDomainLift (coupledChemicalConcentration p D.u t))
          (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  exact ⟨conjugateMildM_intervalDomainLift_contDiffOn_two_interior
      D hu₀ hu₀_meas ht.1 ht.2.le,
    conjugateMildM_coupledChemical_contDiffOn_two_interior
      D hu₀ hu₀_meas ht.1 ht.2.le⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful mild solution and its elliptic resolver jointly discharge the
genuine one-sided Neumann-limit field of `IntervalClassicalRegularityAtoms`. -/
theorem conjugateMildM_coupled_neumannLimits
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1)) :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T →
      (Tendsto (deriv (intervalDomainLift (D.u t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (deriv (intervalDomainLift (D.u t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) ∧
      (Tendsto
          (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Tendsto
          (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) := by
  intro t ht
  exact ⟨conjugateMildM_intervalDomainLift_neumannLimits
      D hu₀ hu₀_meas ht.1 ht.2.le,
    conjugateMildM_coupledChemical_neumannLimits
      D hu₀ hu₀_meas ht.1 ht.2.le⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful mild solution and its elliptic resolver jointly discharge the
closed spatial-C2 field of `IntervalClassicalRegularityAtoms`. -/
theorem conjugateMildM_coupled_closedC2
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1)) :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T →
      (ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (D.u t)) 0 = 0 ∧
          deriv (intervalDomainLift (D.u t)) 1 = 0) ∧
        (ContDiffOn ℝ 2
            (intervalDomainLift (coupledChemicalConcentration p D.u t))
            (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 0 = 0 ∧
          deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 1 = 0) := by
  intro t ht
  exact ⟨conjugateMildM_intervalDomainLift_closedC2_endpointDerivs
      D hu₀ hu₀_meas ht.1 ht.2.le,
    conjugateMildM_coupledChemical_closedC2_endpointDerivs
      D hu₀ hu₀_meas ht.1 ht.2.le⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure intervalDomainConstExtend
  constExtend_continuous constExtend_eq_lift_on_Icc semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem constExtend_eq_apply_unitClip_from_766c08f4b5
    (f : intervalDomainPoint → ℝ) (y : ℝ) :
    intervalDomainConstExtend f y = f (unitClip y) := by
  unfold intervalDomainConstExtend unitClip
  by_cases h0 : y ≤ 0
  · simp only [dif_pos h0]
    congr 1
    apply Subtype.ext
    simp [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
  · simp only [dif_neg h0]
    by_cases h1 : 1 ≤ y
    · simp only [dif_pos h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_right h1]
    · simp only [dif_neg h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h0)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual lifted logistic source is jointly continuous on the faithful
strict-positive-time closed spatial slab. -/
theorem conjugateMildM_logisticLifted_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry (fun t : ℝ => logisticLifted p (D.u t)))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hu := conjugateMildM_jointValue_u D hu₀_bound hu₀_meas
  have hpoly : ContinuousOn
      (fun q : ℝ × ℝ =>
        intervalDomainLift (D.u q.1) q.2 *
          (p.a - p.b * intervalDomainLift (D.u q.1) q.2 ^ p.α))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hu.mul (continuousOn_const.sub
      (continuousOn_const.mul
        (hu.rpow_const (fun _ _ => Or.inr p.hα.le))))
  refine hpoly.congr ?_
  intro q hq
  have hx := (Set.mem_prod.mp hq).2
  simp [Function.uncurry, logisticLifted, intervalLogisticSource,
    intervalDomainLift, hx]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The cutoff constant-extension source is jointly measurable on all of
space-time. -/
theorem conjugateMildMLogisticConstCutoff_measurable
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    Measurable (Function.uncurry (conjugateMildMLogisticConstCutoff D)) := by
  have hsource : Measurable
      (fun q : ℝ × ℝ => logisticLifted p (D.u q.1) q.2) :=
    logisticLifted_joint_measurable_of_hasJoint D.hmeas
  have hclipMap : Continuous
      (fun q : ℝ × ℝ => (q.1, (unitClip q.2).1)) :=
    continuous_fst.prodMk
      (continuous_subtype_val.comp (unitClip_continuous.comp continuous_snd))
  have hcomp : Measurable
      (fun q : ℝ × ℝ => logisticLifted p (D.u q.1) (unitClip q.2).1) :=
    hsource.comp hclipMap.measurable
  have htime : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ D.T} :=
    (isOpen_Ioi.preimage continuous_fst).measurableSet.inter
      (isClosed_Iic.preimage continuous_fst).measurableSet
  have hite : Measurable
      (fun q : ℝ × ℝ =>
        if 0 < q.1 ∧ q.1 ≤ D.T then
          logisticLifted p (D.u q.1) (unitClip q.2).1 else 0) :=
    Measurable.ite htime hcomp measurable_const
  convert hite using 1
  funext q
  by_cases hwin : 0 < q.1 ∧ q.1 ≤ D.T
  · change
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u q.1)) q.2
       else 0) =
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        logisticLifted p (D.u q.1) (unitClip q.2).1 else 0)
    rw [if_pos hwin, if_pos hwin, _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_766c08f4b5]
    simp [logisticLifted, intervalDomainLift]
  · change
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u q.1)) q.2
       else 0) =
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        logisticLifted p (D.u q.1) (unitClip q.2).1 else 0)
    simp [hwin]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every spatial slice of the cutoff representative is globally continuous. -/
theorem conjugateMildMLogisticConstCutoff_continuous
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Continuous (conjugateMildMLogisticConstCutoff D s) := by
  intro s
  by_cases hwin : 0 < s ∧ s ≤ D.T
  · change Continuous (fun y =>
      if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0)
    simp only [hwin]
    apply constExtend_continuous
    have hu : Continuous (D.u s) := D.hcont s hwin.1 hwin.2
    unfold intervalLogisticSource
    exact hu.mul (continuous_const.sub
      (continuous_const.mul (hu.rpow_const (fun _ => Or.inr p.hα.le))))
  · change Continuous (fun y =>
      if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0)
    simpa only [hwin, if_false] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global uniform bound for the cutoff representative. -/
theorem conjugateMildMLogisticConstCutoff_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s y, |conjugateMildMLogisticConstCutoff D s y| ≤
      D.M * (p.a + p.b * D.M ^ p.α) := by
  intro s y
  by_cases hwin : 0 < s ∧ s ≤ D.T
  · change
      |if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0| ≤ _
    rw [if_pos hwin, _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_766c08f4b5]
    have hbound := Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
      p D.hM (fun z => D.hbound s hwin.1 hwin.2 z) (unitClip y).1
    simpa [logisticLifted, intervalDomainLift, (unitClip y).2] using hbound
  · change
      |if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0| ≤ _
    rw [if_neg hwin, abs_zero]
    exact logisticCutoffSource_boundConst_nonneg (p := p) D.hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Integrability of every cutoff representative slice against the physical
interval measure. -/
theorem conjugateMildMLogisticConstCutoff_integrable
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Integrable (conjugateMildMLogisticConstCutoff D s)
      (intervalMeasure 1) := by
  intro s
  exact (conjugateMildMLogisticConstCutoff_continuous D s).continuousOn.integrableOn_Icc
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalCoupledRegularityBootstrap
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The `u`-side time-slice regularity encoded by a genuine closed-space
joint time derivative. -/
theorem ResolverTimeFromJointUTData.u_timeSlices
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) :
    (∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s : ℝ => u s X) t) ∧
    ContinuousOn
      (fun t : ℝ => deriv (fun s : ℝ => u s X) t)
      (Set.Ioo (0 : ℝ) T) := by
  have hfun :
      (fun s : ℝ => intervalDomainLift (u s) X.1) =
        (fun s : ℝ => u s X) := by
    funext s
    simp [intervalDomainLift]
  have hut_cont : ContinuousOn (fun t : ℝ => ut t X.1)
      (Set.Ioo (0 : ℝ) T) := by
    exact H.jointTimeDeriv.comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => Set.mem_prod.mpr ⟨ht, X.2⟩)
  refine ⟨?_, hut_cont.congr ?_⟩
  · intro t ht
    have hderiv := H.hasTimeDeriv t ht X.1 X.2
    rw [hfun] at hderiv
    exact hderiv.differentiableAt
  · intro t ht
    have hderiv := H.hasTimeDeriv t ht X.1 X.2
    rw [hfun] at hderiv
    exact hderiv.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The literal lifted `u_t` field is jointly continuous up to both spatial
endpoints. -/
theorem ResolverTimeFromJointUTData.u_timeDeriv_jointContinuousOn_closed
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine H.jointTimeDeriv.congr ?_
  intro q hq
  obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
  simpa [Function.uncurry] using
    (H.hasTimeDeriv q.1 ht q.2 hx).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Interior restriction of the genuine lifted `u_t` continuity theorem. -/
theorem ResolverTimeFromJointUTData.u_timeDeriv_jointContinuousOn_interior
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) :=
  H.u_timeDeriv_jointContinuousOn_closed.mono
    (Set.prod_mono_right Set.Ioo_subset_Icc_self)
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (constExtend_eq_lift_on_Icc intervalDomainConstExtend intervalDomainLift intervalDomainPoint
  intervalMeasure semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Away from zero lag, the literal Hessian of a fixed full-semigroup slice
is jointly continuous in lag and closed physical space. -/
theorem intervalFullSemigroupOperator_secondDeriv_jointContinuousOn_Ioi_Icc
    {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 h z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hspec :=
    Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
      hM
  refine (hspec.mono (Set.prod_mono (fun _ hq ↦ hq) (fun _ _ ↦ Set.mem_univ _))).congr ?_
  intro q hq
  exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    hq.1 hh hM hq.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint positive-lag continuity of the literal Hessian of a lifted subtype
datum.  The zero-extension is never treated as continuous: the semigroup is
first replaced by the continuous clipped extension, which agrees with it on
the whole support of the interval measure. -/
theorem intervalFullSemigroupOperator_lift_secondDeriv_jointContinuousOn_Ioi_Icc
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : Continuous u₀) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
          (intervalDomainLift u₀) z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  let f : ℝ → ℝ := fun y ↦ u₀ (unitClip y)
  have hf : Continuous f := hu₀.comp unitClip_continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ := max B 0
  have hC : 0 ≤ C := le_max_right B 0
  have hf_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ C := by
    intro y hy
    have hyB := hB y hy
    rw [Real.norm_eq_abs] at hyB
    exact hyB.trans (le_max_left B 0)
  have hcoeff : ∀ n, |cosineCoeffs f n| ≤ 2 * C :=
    Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_abs_le_of_continuous_bounded
      hf.continuousOn hC hf_bound
  have hbase :=
    intervalFullSemigroupOperator_secondDeriv_jointContinuousOn_Ioi_Icc
      hf hcoeff
  have hlift_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift u₀ y = f y := by
    intro y hy
    simp [f, intervalDomainLift, hy, unitClip_of_mem hy]
  have hsemigroup : ∀ r z,
      intervalFullSemigroupOperator r (intervalDomainLift u₀) z =
        intervalFullSemigroupOperator r f z := by
    intro r z
    exact intervalFullSemigroupOperator_congr_on_Icc hlift_eq z
  refine hbase.congr ?_
  intro q _hq
  have hspace :
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
        (intervalDomainLift u₀) z) =
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 f z) := by
    funext z
    exact hsemigroup q.1 z
  change deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
        (intervalDomainLift u₀) z) y) q.2 =
    deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 f z) y) q.2
  rw [hspace]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- An arbitrary positive full-semigroup step composed after a positive
conjugate step agrees with the summed conjugate step on a genuine
neighbourhood of every physical endpoint. -/
theorem intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc_of_add
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (fun z ↦ intervalFullSemigroupOperator a
        (fun w ↦ intervalConjugateKernelOperator b Q w) z) =ᶠ[nhds x]
      (fun z ↦ intervalConjugateKernelOperator (a + b) Q z) := by
  let B : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator b Q z
  let F : ℝ → ℝ := fun z ↦ intervalFullSemigroupOperator a B z
  let J : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator (a + b) Q z
  have hEqOn : Set.EqOn F J (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    dsimp [F, J, B]
    exact intervalFullSemigroupOperator_comp_conjugateKernel
      ha hb hQcont hQint hQbound hz
  have hEqOpen : Set.EqOn F J (Set.Ioo (-1 : ℝ) 2) := by
    intro z hz
    by_cases hz0 : z < 0
    · have hnz : -z ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hz.1, hz.2]
      calc
        F z = F (-z) := by
          dsimp [F]
          exact (Chemotaxis.intervalFullSemigroupOperator_even_zero a B z).symm
        _ = J (-z) := hEqOn hnz
        _ = J z := by
          dsimp [J]
          exact
            Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_even_zero
              (a + b) Q z
    · by_cases hz1 : z ≤ 1
      · exact hEqOn ⟨le_of_not_gt hz0, hz1⟩
      · have htwoz : 2 - z ∈ Set.Icc (0 : ℝ) 1 := by
          constructor <;> linarith [hz.1, hz.2]
        calc
          F z = F (2 - z) := by
            dsimp [F]
            exact (Chemotaxis.intervalFullSemigroupOperator_even_one a B z).symm
          _ = J (2 - z) := hEqOn htwoz
          _ = J z := by
            dsimp [J]
            exact
              Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_even_one
                (a + b) Q z
  have hxOpen : x ∈ Set.Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [hx.1, hx.2]
  filter_upwards [isOpen_Ioo.mem_nhds hxOpen] with z hz
  simpa [F, J, B] using hEqOpen hz
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Away from zero lag, the literal Hessian of a fixed conjugate-kernel
slice is jointly continuous in lag and closed physical space. -/
theorem intervalConjugateKernelOperator_secondDeriv_jointContinuousOn_Ioi_Icc
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator q.1 Q z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro q hq
  rcases q with ⟨r, x⟩
  have hr : 0 < r := hq.1
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := hq.2
  let b : ℝ := r / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; linarith
  let B : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator b Q z
  have hBdiff : Differentiable ℝ B := fun z ↦
    (Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
      hb hQint hQbound z).differentiableAt
  have hBcont : Continuous B := hBdiff.continuous
  obtain ⟨MB, hMB⟩ :=
    intervalConjugateKernelOperator_cosineCoeff_bounded hb hQcont
  let G : ℝ × ℝ → ℝ := fun w ↦
    unitIntervalCosineHeatSecondValue (w.1 - b) (cosineCoeffs B) w.2
  have hGAt : ContinuousAt G (r, x) := by
    have hspec :=
      Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
        hMB
    have hmem : (r - b, x) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      ⟨sub_pos.mpr hbr, Set.mem_univ x⟩
    have hspecAt := hspec.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)
    have hmap : ContinuousAt (fun w : ℝ × ℝ ↦ (w.1 - b, w.2)) (r, x) := by
      fun_prop
    have hcomp := ContinuousAt.comp (x := (r, x)) hspecAt hmap
    exact hcomp
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1
  have hagree : ∀ w ∈ S, b < w.1 →
      (fun w : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator w.1 Q z) y) w.2)
      w = G w := by
    intro w hw hbw
    have hlag : 0 < w.1 - b := sub_pos.mpr hbw
    have hev := intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc_of_add
      hlag hb hQcont hQint hQbound hw.2
    calc
      deriv (fun y : ℝ ↦ deriv
          (fun z : ℝ ↦ intervalConjugateKernelOperator w.1 Q z) y) w.2 =
          deriv (fun y : ℝ ↦ deriv
            (fun z : ℝ ↦ intervalFullSemigroupOperator (w.1 - b) B z) y) w.2 := by
        have heqLag : w.1 - b + b = w.1 := by ring
        simpa [B, heqLag] using hev.deriv.deriv_eq.symm
      _ = G w := intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
        hlag hBcont hMB hw.2
  have hb_event : ∀ᶠ w in nhds (r, x), b < w.1 := by
    filter_upwards [prod_mem_nhds (Ioi_mem_nhds hbr) univ_mem] with w hw
    exact hw.1
  have heq :
      (fun w : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator w.1 Q z) y) w.2)
        =ᶠ[nhdsWithin (r, x) S] G := by
    filter_upwards [self_mem_nhdsWithin,
      hb_event.filter_mono nhdsWithin_le_nhds] with w hwS hbw
    exact hagree w hwS hbw
  exact (hGAt.continuousWithinAt.congr_of_eventuallyEq heq
    (hagree (r, x) hq hbr))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A conjugate-kernel Hessian history cut off strictly before the target
time is jointly continuous in target time and interior space. -/
theorem intervalConjugateDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint
    {a t x CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t)
    {Q : ℝ → ℝ → ℝ}
    (hQ_meas : Measurable (Function.uncurry Q))
    (hQ_cont : ∀ s, Continuous (Q s))
    (hQ_int : ∀ s, Integrable (Q s) (intervalMeasure 1))
    (hQ_bound : ∀ s y, |Q s y| ≤ CQ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousWithinAt
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s) (Q s) z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1)
      (t, x) := by
  let d : ℝ := (t - a) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let c : ℝ := a + d
  have hct : c < t := by dsimp [c, d]; linarith
  let B : ℝ :=
    (5 * Real.sqrt 2 / 2) * (d / 2) ^ (-(1 : ℝ)) *
      (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
        (d / 2) ^ (-(1 / 2) : ℝ) * CQ)
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1
  have hnear0 : Set.Ioi c ×ˢ Set.univ ∈ nhds (t, x) :=
    prod_mem_nhds (Ioi_mem_nhds hct) univ_mem
  have hnear : Set.Ioi c ×ˢ Set.univ ∈ nhdsWithin (t, x) S :=
    Filter.mem_inf_of_left hnear0
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (s := S)
    (bound := fun _ : ℝ ↦ B) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
    have hqc : c < q.1 := hq.1
    have hqa : a < q.1 := by
      dsimp [c] at hqc
      linarith [hd]
    have hq0 : 0 < q.1 := lt_of_le_of_lt ha0 hqa
    have hsecond : ∀ s ∈ Set.Ioo (0 : ℝ) q.1,
        DifferentiableAt ℝ
          (fun z ↦ deriv
            (fun w ↦ intervalConjugateKernelOperator (q.1 - s) (Q s) w) z) q.2 := by
      intro s hs
      exact intervalConjugateKernelOperator_hasDerivAt_deriv_of_split_Icc
        (sub_pos.mpr hs.2) (hQ_cont s) (hQ_int s) (hQ_bound s) hqS.2
    have hm :=
      intervalConjugateKernelOperator_s_dependent_secondDeriv_aestronglyMeasurable_x
        hq0 hQ_meas hQ_int hQ_bound hsecond
    have hsub : Set.uIoc (0 : ℝ) a ⊆ Set.uIoc (0 : ℝ) q.1 := by
      rw [Set.uIoc_of_le ha0, Set.uIoc_of_le hq0.le]
      exact Set.Ioc_subset_Ioc le_rfl hqa.le
    exact hm.mono_measure (Measure.restrict_mono hsub le_rfl)
  · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
    filter_upwards with s hs
    rw [Set.uIoc_of_le ha0] at hs
    have hqc : c < q.1 := hq.1
    dsimp [c] at hqc
    have hlag : 0 < q.1 - s := by linarith [hd, hs.2, hqc]
    have hdlag : d ≤ q.1 - s := by linarith [hs.2, hqc]
    have hraw := intervalConjugateKernelOperator_timeDeriv_abs_le_of_lower
      hd hdlag (hQ_cont s) (hQ_int s) (hQ_bound s)
        hqS.2
    rw [(intervalConjugateKernelOperator_hasDerivAt_time_secondDeriv_Icc
      hlag (hQ_cont s) (hQ_int s) (hQ_bound s)
        hqS.2).deriv] at hraw
    simpa [B, Real.norm_eq_abs] using hraw
  · filter_upwards with s hs
    rw [Set.uIoc_of_le ha0] at hs
    have hlag : 0 < t - s := by linarith [hs.2, hat]
    have hbase :=
      intervalConjugateKernelOperator_secondDeriv_jointContinuousOn_Ioi_Icc
        (hQ_cont s) (hQ_int s) (hQ_bound s)
    let L : Set (ℝ × ℝ) := Set.Ioi s ×ˢ Set.Icc (0 : ℝ) 1
    have hcomp : ContinuousOn
        (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
          (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s) (Q s) z) y) q.2)
        L := by
      apply hbase.comp
        (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ (q.1 - s, q.2))).continuousOn
      intro q hq
      have hmapmem : (q.1 - s, q.2) ∈
          Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1 := by
        change 0 < q.1 - s ∧ q.2 ∈ Set.Icc (0 : ℝ) 1
        exact ⟨sub_pos.mpr hq.1, hq.2⟩
      exact hmapmem
    have hst : s < t := hs.2.trans_lt hat
    have hmemL : (t, x) ∈ L := by
      change s < t ∧ x ∈ Set.Icc (0 : ℝ) 1
      exact ⟨hst, hx⟩
    have hopen : Set.Ioi s ×ˢ Set.univ ∈ nhds (t, x) :=
      prod_mem_nhds (Ioi_mem_nhds hst) univ_mem
    have hlocal : L ∈ nhdsWithin (t, x) S := by
      have hinter := Filter.inter_mem (Filter.mem_inf_of_left hopen)
        (self_mem_nhdsWithin (a := (t, x)) (s := S))
      refine Filter.mem_of_superset hinter ?_
      intro q hq
      exact ⟨hq.1.1, hq.2.2⟩
    exact (hcomp.continuousWithinAt hmemL).mono_of_mem_nhdsWithin hlocal
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainChemotaxisDivM intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalResolverWeakBounds (intervalNeumannResolverGradHolderWeight
  intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
  resolverGradReal_holder_Icc_of_bounded_smallTheta)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the whole physical closed interval, the ordinary derivative of the
actual coupled resolver value agrees with the weak resolver-gradient series.
The interior is the weak continuous-source derivative bridge; at the two
endpoints both sides are zero. -/
theorem conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) x =
      resolverGradReal p (D.u t) x := by
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · subst x
    rw [(conjugateMildM_coupledChemical_closedC2_endpointDerivs
      D hu₀_bound hu₀_meas ht htT).2.1, resolverGradReal_zero]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · subst x
      rw [(conjugateMildM_coupledChemical_closedC2_endpointDerivs
        D hu₀_bound hu₀_meas ht htT).2.2, resolverGradReal_one]
    · have hUcont : ContinuousOn (intervalDomainLift (D.u t))
          (Set.Icc (0 : ℝ) 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1)
            (intervalDomainLift (D.u t)) = D.u t := by
          ext ⟨z, hz⟩
          simp [Set.domRestrict, intervalDomainLift, hz]
        rw [heq]
        exact D.hcont t ht htT
      have hraw :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont ⟨hx0, hx1⟩
      simpa [coupledChemicalConcentration] using hraw.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At every positive-time interior point, the representative is exactly the
ordinary derivative of the actual weak chemotaxis flux. -/
theorem deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (chemFluxMLifted p (D.u t)) x =
      conjugateMildMChemDivJointRep p D.u t x := by
  have hcomponents := conjugateMildM_chemFlux_deriv_eq_components
    D hu₀_bound hu₀_meas ht htT hx
  dsimp only at hcomponents
  rw [hcomponents,
    conjugateMildM_resolverGrad_deriv_eq_physical D ht htT hx]
  have hvx := conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
    D hu₀_bound hu₀_meas ht htT (Set.Ioo_subset_Icc_self hx)
  rw [← hvx]
  simp only [conjugateMildMChemDivJointRep, coupledChemicalConcentration]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The literal physical divergence source agrees on the open spatial
interval with the jointly continuous representative. -/
theorem intervalDomainMChemotaxisDiv_eq_conjugateMildMChemDivJointRep_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainChemotaxisDivM p (D.u t)
        (coupledChemicalConcentration p D.u t)
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ =
      conjugateMildMChemDivJointRep p D.u t x := by
  have heq :
      (fun y : ℝ => intervalDomainLift (D.u t) y ^ p.m *
          deriv (intervalDomainLift
            (coupledChemicalConcentration p D.u t)) y /
          (1 + intervalDomainLift
            (coupledChemicalConcentration p D.u t) y) ^ p.β)
        =ᶠ[𝓝 x] chemFluxMLifted p (D.u t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
      D hu₀_bound hu₀_meas ht htT (Set.Ioo_subset_Icc_self hy)]
    rfl
  unfold intervalDomainChemotaxisDivM
  rw [heq.deriv_eq]
  exact deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
    D hu₀_bound hu₀_meas ht htT hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On every positive-time late strip, the representative has exactly the
interior spatial Holder control consumed by the generic Duhamel theorem.  No
uniform bound as the lower cutoff tends to zero is asserted. -/
theorem conjugateMildMChemDivJointRep_positiveTime_holder_uniform
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ eta H : ℝ, 0 < eta ∧ eta < 1 ∧ 0 ≤ H ∧
      ∀ t, τ ≤ t → t ≤ D.T →
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
          |conjugateMildMChemDivJointRep p D.u t x -
            conjugateMildMChemDivJointRep p D.u t y| ≤
              H * |x - y| ^ eta := by
  obtain ⟨eta, H, heta0, heta1, hH, hholder⟩ :=
    conjugateMildM_chemFlux_deriv_positiveTime_holder_uniform
      D hu₀_bound hu₀_meas hτ
  refine ⟨eta, H, heta0, heta1, hH, ?_⟩
  intro t hτt htT x hx y hy
  have ht : 0 < t := hτ.trans_le hτt
  rw [← deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
      D hu₀_bound hu₀_meas ht htT hx,
    ← deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
      D hu₀_bound hu₀_meas ht htT hy]
  exact hholder t hτt htT x hx y hy
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainM intervalDomainChemotaxisDivM intervalDomainLaplacian intervalDomainLift
  intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM chemFluxMLifted)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Direct target-time differentiation of all three faithful mild-equation
legs at a positive interior time and spatial point. -/
theorem conjugateMildM_intervalDomainLift_hasDerivAt_time_expanded
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => intervalDomainLift (D.u tau) x)
      (deriv (fun y : ℝ => deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
        + (-p.χ₀) *
          ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (D.u s)) z) y) x)
            + deriv (chemFluxMLifted p (D.u t)) x)
        + ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) z) y) x)
            + logisticLifted p (D.u t) x))
      t := by
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hinit :=
    intervalFullSemigroupOperator_lift_hasDerivAt_time_secondDeriv_Icc
      hu₀_cont ht hxIcc
  have hchem := conjugateMildM_chemDuhamel_hasDerivAt_time
    D hu₀_bound hu₀_meas ht htT hx
  have hlog := conjugateMildM_logisticDuhamel_hasDerivAt_time
    D hu₀_bound hu₀_meas ht htT hxIcc
  let rhs : ℝ → ℝ := fun tau =>
    intervalFullSemigroupOperator tau (intervalDomainLift u₀) x
      + (-p.χ₀) * (∫ s in (0 : ℝ)..tau,
          intervalConjugateKernelOperator (tau - s)
            (chemFluxMLifted p (D.u s)) x)
      + ∫ s in (0 : ℝ)..tau,
          intervalFullSemigroupOperator (tau - s)
            (logisticLifted p (D.u s)) x
  have hrhs : HasDerivAt rhs
      (deriv (fun y : ℝ => deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
        + (-p.χ₀) *
          ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (D.u s)) z) y) x)
            + deriv (chemFluxMLifted p (D.u t)) x)
        + ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) z) y) x)
            + logisticLifted p (D.u t) x)) t := by
    dsimp [rhs]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hlog
  have hev :
      (fun tau : ℝ => intervalDomainLift (D.u tau) x) =ᶠ[nhds t] rhs := by
    filter_upwards [Ioo_mem_nhds ht htT] with tau htau
    have hm := D.hmild tau htau.1 htau.2.le ⟨x, hxIcc⟩
    simpa [rhs, intervalDomainLift, hxIcc, intervalConjugateDuhamelMapM] using hm
  exact hev.hasDerivAt_iff.mpr hrhs
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful mild solution satisfies the literal parabolic `u` equation
at every positive interior space-time point. -/
theorem conjugateMildM_intervalDomainLift_hasDerivAt_time_pde
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => intervalDomainLift (D.u tau) x)
      (intervalDomainLaplacian (D.u t)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩
        - p.χ₀ * intervalDomainChemotaxisDivM p (D.u t)
          (coupledChemicalConcentration p D.u t)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩
        + D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
          (p.a - p.b * (D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ p.α))
      t := by
  have htime := conjugateMildM_intervalDomainLift_hasDerivAt_time_expanded
    D hu₀_cont hu₀_bound hu₀_meas ht htT hx
  let I₂ : ℝ := deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator t
      (intervalDomainLift u₀) z) y) x
  let Iker : ℝ := ∫ z, deriv (fun y : ℝ => deriv
    (fun w : ℝ => intervalNeumannFullKernel t w z) y) x *
      intervalDomainLift u₀ z ∂(intervalMeasure 1)
  let C₂ : ℝ := ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) y) x
  let R₂ : ℝ := ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator (t - s)
      (logisticLifted p (D.u s)) z) y) x
  let Qx : ℝ := deriv (chemFluxMLifted p (D.u t)) x
  let Lx : ℝ := logisticLifted p (D.u t) x
  let U₂ : ℝ := deriv
    (fun y : ℝ => deriv (intervalDomainLift (D.u t)) y) x
  change HasDerivAt _ (I₂ + (-p.χ₀) * (C₂ + Qx) + (R₂ + Lx)) t at htime
  have hinit₂ :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
      ht hu₀_meas hu₀_bound x
  have hI₂ : I₂ = Iker := by
    simpa [I₂, Iker] using hinit₂.deriv
  have hspace := conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
    D hu₀_bound hu₀_meas ht htT.le hx
  have hU₂ : U₂ = Iker + (-p.χ₀) * C₂ + R₂ := by
    simpa [U₂, Iker, C₂, R₂] using hspace.deriv
  have hQx : Qx = intervalDomainChemotaxisDivM p (D.u t)
      (coupledChemicalConcentration p D.u t)
      ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
    dsimp [Qx]
    calc
      deriv (chemFluxMLifted p (D.u t)) x =
          conjugateMildMChemDivJointRep p D.u t x :=
        deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas ht htT.le hx
      _ = intervalDomainChemotaxisDivM p (D.u t)
          (coupledChemicalConcentration p D.u t)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩ :=
        (intervalDomainMChemotaxisDiv_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas ht htT.le hx).symm
  have hLx : Lx = D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
      (p.a - p.b * (D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ p.α) := by
    simp [Lx, logisticLifted, intervalLogisticSource,
      intervalDomainLift, Set.Ioo_subset_Icc_self hx]
  have hUlap : U₂ = intervalDomainLaplacian (D.u t)
      ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
    rfl
  have hcoef :
      I₂ + (-p.χ₀) * (C₂ + Qx) + (R₂ + Lx) =
        intervalDomainLaplacian (D.u t)
            ⟨x, Set.Ioo_subset_Icc_self hx⟩
          - p.χ₀ * intervalDomainChemotaxisDivM p (D.u t)
            (coupledChemicalConcentration p D.u t)
            ⟨x, Set.Ioo_subset_Icc_self hx⟩
          + D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
            (p.a - p.b *
              (D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ p.α) := by
    rw [hI₂]
    calc
      Iker + (-p.χ₀) * (C₂ + Qx) + (R₂ + Lx) =
          (Iker + (-p.χ₀) * C₂ + R₂) +
            (-p.χ₀) * Qx + Lx := by ring
      _ = U₂ + (-p.χ₀) * Qx + Lx := by rw [← hU₂]
      _ = _ := by rw [hUlap, hQx, hLx]; ring
  exact htime.congr_deriv hcoef
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise derivative form of the literal `u` equation on the subtype
domain. -/
theorem conjugateMildM_timeDeriv_eq_pde_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t < D.T)
    {X : intervalDomainPoint} (hX : X.1 ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun tau : ℝ => D.u tau X) t =
      intervalDomainLaplacian (D.u t) X
        - p.χ₀ * intervalDomainChemotaxisDivM p (D.u t)
          (coupledChemicalConcentration p D.u t) X
        + D.u t X * (p.a - p.b * (D.u t X) ^ p.α) := by
  have hmain := conjugateMildM_intervalDomainLift_hasDerivAt_time_pde
    D hu₀_cont hu₀_bound hu₀_meas ht htT hX
  have hfun : (fun tau : ℝ => D.u tau X) =
      fun tau : ℝ => intervalDomainLift (D.u tau) X.1 := by
    funext tau
    simp [intervalDomainLift]
  rw [hfun]
  simpa using hmain.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `BoundedDomainData.timeDeriv` form consumed by the classical-solution
assembly. -/
theorem conjugateMildM_intervalDomainM_pde_u
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t < D.T)
    {X : intervalDomainPoint} (hX : X ∈ intervalDomainM.inside) :
    intervalDomainM.timeDeriv D.u t X =
      intervalDomainM.laplacian (D.u t) X
        - p.χ₀ * intervalDomainM.chemotaxisDiv p (D.u t)
          (coupledChemicalConcentration p D.u t) X
        + D.u t X * (p.a - p.b * (D.u t X) ^ p.α) := by
  change deriv (fun tau : ℝ => D.u tau X) t = _
  exact conjugateMildM_timeDeriv_eq_pde_interior
    D hu₀_cont hu₀_bound hu₀_meas ht htT hX
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM chemFluxMLifted)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Direct target-time differentiation of all three faithful mild-equation
legs at every point of the closed physical interval. -/
theorem conjugateMildM_intervalDomainLift_hasDerivAt_time_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ ↦ intervalDomainLift (D.u tau) x)
      (conjugateMildMTimeDerivJointRep D t x) t := by
  have hinit :=
    intervalFullSemigroupOperator_lift_hasDerivAt_time_secondDeriv_Icc
      hu₀_cont ht hx
  have hchem := conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
    D hu₀_bound hu₀_meas ht htT hx
  have hlog := conjugateMildM_logisticDuhamel_hasDerivAt_time
    D hu₀_bound hu₀_meas ht htT hx
  let rhs : ℝ → ℝ := fun tau ↦
    intervalFullSemigroupOperator tau (intervalDomainLift u₀) x
      + (-p.χ₀) * (∫ s in (0 : ℝ)..tau,
          intervalConjugateKernelOperator (tau - s)
            (chemFluxMLifted p (D.u s)) x)
      + ∫ s in (0 : ℝ)..tau,
          intervalFullSemigroupOperator (tau - s)
            (logisticLifted p (D.u s)) x
  have hrhs : HasDerivAt rhs (conjugateMildMTimeDerivJointRep D t x) t := by
    dsimp [rhs, conjugateMildMTimeDerivJointRep]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hlog
  have hev :
      (fun tau : ℝ ↦ intervalDomainLift (D.u tau) x) =ᶠ[nhds t] rhs := by
    filter_upwards [Ioo_mem_nhds ht htT] with tau htau
    have hm := D.hmild tau htau.1 htau.2.le ⟨x, hx⟩
    simpa [rhs, intervalDomainLift, hx, intervalConjugateDuhamelMapM] using hm
  exact hev.hasDerivAt_iff.mpr hrhs
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (constExtend_eq_lift_on_Icc intervalDomainConstExtend intervalDomainLift intervalDomainPoint
  intervalMeasure semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_continuous_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 def jointChemFluxBoundConst_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) : ℝ :=
  D.M ^ p.m * (Real.sqrt (∑' k : ℕ,
    (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
      (2 * (p.ν * D.M ^ p.γ)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxBoundConst_nonneg_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    0 ≤ _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b D := by
  unfold _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b
  exact mul_nonneg (Real.rpow_nonneg D.hM.le _)
    (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_measurable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    Measurable (Function.uncurry (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D)) := by
  have hbase := chemFluxMLifted_uncurry_measurable
    (p := p) (u := D.u) D.hmeas
  unfold _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b
  refine Measurable.ite ?_ hbase measurable_const
  exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
    ((isClosed_Iic.preimage continuous_fst).measurableSet)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_bound_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s y, |_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s y| ≤ _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b D := by
  intro s y
  unfold _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b
  split_ifs with hs
  · exact chemFluxMLifted_abs_le_of_pos_slice p D.hc D.floor_le_bound
      (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
        (D.hcont s hs.1 hs.2) y
  · simpa using _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_nonneg_from_bdcf17761b D
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_continuous_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Continuous (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s) := by
  intro s
  unfold _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b
  split_ifs with hs
  · exact chemFluxMLifted_continuous_of_pos_slice p D.hc D.floor_le_bound
      (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
        (D.hcont s hs.1 hs.2)
  · exact continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_integrable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Integrable (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s) (intervalMeasure 1) := by
  intro s
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  exact (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_continuous_from_bdcf17761b D s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointConstExtend_eq_apply_unitClip_from_bdcf17761b
    (f : intervalDomainPoint → ℝ) (y : ℝ) :
    intervalDomainConstExtend f y = f (unitClip y) := by
  unfold intervalDomainConstExtend unitClip
  by_cases h0 : y ≤ 0
  · simp only [dif_pos h0]
    congr 1
    apply Subtype.ext
    simp [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
  · simp only [dif_neg h0]
    by_cases h1 : 1 ≤ y
    · simp only [dif_pos h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_right h1]
    · simp only [dif_neg h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h0)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_measurable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    Measurable (Function.uncurry (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a)) := by
  let A : Set (ℝ × ℝ) := {q | a < q.1 ∧ q.1 < D.T}
  let R : ℝ × ℝ → ℝ := fun q =>
    conjugateMildMChemDivJointRep p D.u q.1 (unitClip q.2).1
  have hmap : Continuous
      (fun q : ℝ × ℝ => (q.1, (unitClip q.2).1)) :=
    continuous_fst.prodMk
      (continuous_subtype_val.comp (unitClip_continuous.comp continuous_snd))
  have hR : ContinuousOn R A := by
    apply (conjugateMildMChemDivJointRep_jointContinuousOn
      D hu₀_bound hu₀_meas).comp hmap.continuousOn
    intro q hq
    exact Set.mem_prod.mpr
      ⟨⟨ha.trans_lt hq.1, hq.2⟩, (unitClip q.2).2⟩
  have hA : MeasurableSet A :=
    ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isOpen_Iio.preimage continuous_fst).measurableSet)
  have hpiece : Function.uncurry (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a) =
      A.piecewise R (fun _ => 0) := by
    funext q
    by_cases hq : q ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hq]
      have hq' : a < q.1 ∧ q.1 < D.T := by simpa [A] using hq
      change (if a < q.1 ∧ q.1 < D.T then
          intervalDomainConstExtend
            (fun x : intervalDomainPoint =>
              conjugateMildMChemDivJointRep p D.u q.1 x.1) q.2 else 0) = _
      rw [if_pos hq', _root_.Chemotaxis.Paper2.jointConstExtend_eq_apply_unitClip_from_bdcf17761b]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hq]
      have hq' : ¬ (a < q.1 ∧ q.1 < D.T) := by simpa [A] using hq
      change (if a < q.1 ∧ q.1 < D.T then
          intervalDomainConstExtend
            (fun x : intervalDomainPoint =>
              conjugateMildMChemDivJointRep p D.u q.1 x.1) q.2 else 0) = 0
      rw [if_neg hq']
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise hR continuousOn_const hA
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_continuous_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ s, Continuous (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s) := by
  intro s
  by_cases hs : a < s ∧ s < D.T
  · rw [show _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s =
        intervalDomainConstExtend
          (fun x : intervalDomainPoint =>
            conjugateMildMChemDivJointRep p D.u s x.1) by
      funext y
      simp [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, hs]]
    apply Chemotaxis.IntervalDomain.constExtend_continuous
    have hslice : ContinuousOn
        (fun x : intervalDomainPoint =>
          conjugateMildMChemDivJointRep p D.u s x.1) Set.univ := by
      apply (conjugateMildMChemDivJointRep_jointContinuousOn
        D hu₀_bound hu₀_meas).comp
        (continuous_const.prodMk continuous_subtype_val).continuousOn
      intro x _hx
      exact Set.mem_prod.mpr ⟨⟨ha.trans_lt hs.1, hs.2⟩, x.2⟩
    simpa only [continuousOn_univ] using hslice
  · rw [show _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s = fun _ : ℝ => 0 by
      funext y
      simp [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, hs]]
    exact continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_integrable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ s, Integrable (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s) (intervalMeasure 1) := by
  intro s
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  exact (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_continuous_from_bdcf17761b
    D hu₀_bound hu₀_meas ha s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_bounded_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s y, |_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s y| ≤ C := by
  obtain ⟨C, hC, hraw⟩ :=
    conjugateMildM_chemFlux_deriv_positiveTime_uniformBound
      D hu₀_bound hu₀_meas ha
  refine ⟨C, hC, ?_⟩
  intro s y
  by_cases hs : a < s ∧ s < D.T
  · rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_pos hs,
      _root_.Chemotaxis.Paper2.jointConstExtend_eq_apply_unitClip_from_bdcf17761b]
    let R : ℝ → ℝ := conjugateMildMChemDivJointRep p D.u s
    have hRcont : ContinuousOn R (Set.Icc (0 : ℝ) 1) := by
      apply (conjugateMildMChemDivJointRep_jointContinuousOn
        D hu₀_bound hu₀_meas).comp
        (continuous_const.prodMk continuous_id).continuousOn
      intro z hz
      exact Set.mem_prod.mpr ⟨⟨ha.trans hs.1, hs.2⟩, hz⟩
    have hRIoo : ∀ z ∈ Set.Ioo (0 : ℝ) 1, |R z| ≤ C := by
      intro z hz
      rw [show R z = deriv (chemFluxMLifted p (D.u s)) z by
        symm
        exact deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas (ha.trans hs.1) hs.2.le hz]
      exact hraw s hs.1.le hs.2.le z hz
    have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
      closure_Ioo (by norm_num)
    have hzcl : (unitClip y).1 ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [hcl]
      exact (unitClip y).2
    exact le_on_closure (s := Set.Ioo (0 : ℝ) 1)
      (f := fun z => |R z|) (g := fun _ => C) hRIoo
      (by simpa [hcl] using hRcont.abs) continuousOn_const hzcl
  · rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_neg hs, abs_zero]
    exact hC
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_positiveStripHolder_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    (a : ℝ) :
    ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ D.T →
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            |_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s x -
              _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s y| ≤
                HQ * |x - y| ^ theta := by
  intro tau htau
  obtain ⟨theta, HQ, htheta0, htheta1, hHQ, hraw⟩ :=
    conjugateMildMChemDivJointRep_positiveTime_holder_uniform
      D hu₀_bound hu₀_meas htau
  refine ⟨theta, HQ, htheta0, htheta1, hHQ, ?_⟩
  intro s htaus hsT x hx y hy
  by_cases hs : a < s ∧ s < D.T
  · have hLx : _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s x =
        conjugateMildMChemDivJointRep p D.u s x := by
      rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_pos hs,
        constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self hx)]
      simp [intervalDomainLift, Set.Ioo_subset_Icc_self hx]
    have hLy : _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s y =
        conjugateMildMChemDivJointRep p D.u s y := by
      rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_pos hs,
        constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self hy)]
      simp [intervalDomainLift, Set.Ioo_subset_Icc_self hy]
    rw [hLx, hLy]
    exact hraw s htaus hsT x hx y hy
  · simp only [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_neg hs, sub_self, abs_zero]
    exact mul_nonneg hHQ (Real.rpow_nonneg (abs_nonneg _) _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the actual chemotaxis Hessian on any strip whose
lower endpoint is strictly positive. -/
 theorem conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn_after
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 < a) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s)
          (chemFluxMLifted p (D.u s)) z) y) q.2)
      (Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let Qc : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D
  let L : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a
  let S : Set (ℝ × ℝ) := Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1
  have hQc_meas : Measurable (Function.uncurry Qc) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_measurable_from_bdcf17761b D
  have hQc_cont : ∀ s, Continuous (Qc s) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_continuous_from_bdcf17761b D
  have hQc_int : ∀ s, Integrable (Qc s) (intervalMeasure 1) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_integrable_from_bdcf17761b D
  have hQc_bound : ∀ s y, |Qc s y| ≤ _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b D := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_bound_from_bdcf17761b D
  have hOldCont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s) (Qc s) z) y) q.2)
      S := by
    intro q hq
    have hbase :=
      intervalConjugateDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint
        ha.le hq.1.1 hQc_meas hQc_cont hQc_int hQc_bound hq.2
    exact hbase.mono (by
      intro z hz
      exact Set.mem_prod.mpr ⟨ha.trans hz.1.1, hz.2⟩)
  obtain ⟨CL, hCL, hLbound⟩ :=
    _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_bounded_from_bdcf17761b D hu₀_bound hu₀_meas ha
  have hLmeas : Measurable (Function.uncurry L) := by
    simpa [L] using _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_measurable_from_bdcf17761b
      D hu₀_bound hu₀_meas ha.le
  have hLcont : ∀ s, Continuous (L s) := by
    simpa [L] using _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_continuous_from_bdcf17761b
      D hu₀_bound hu₀_meas ha.le
  have hLint : ∀ s, Integrable (L s) (intervalMeasure 1) := by
    simpa [L] using _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_integrable_from_bdcf17761b
      D hu₀_bound hu₀_meas ha.le
  have hLholder : ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ D.T →
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            |L s x - L s y| ≤ HQ * |x - y| ^ theta := by
    simpa [L] using
      (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_positiveStripHolder_from_bdcf17761b
        D hu₀_bound hu₀_meas a)
  have hLateBase :=
    intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
      D.hT hLmeas hLcont hLint hLbound hLholder
  have hLateCont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (L s) z) y) q.2)
      S :=
    hLateBase.mono (by
      intro q hq
      exact Set.mem_prod.mpr ⟨⟨ha.trans hq.1.1, hq.1.2⟩, hq.2⟩)
  have hsum := hOldCont.add hLateCont
  refine hsum.congr ?_
  intro q hq
  simpa [Qc, L, S] using
    (conjugateMildM_chemHessian_decomposition_after
      D hu₀_bound hu₀_meas ha hq.1.1 hq.1.2 hq.2).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Hessian history of the faithful chemotaxis Duhamel leg is jointly
continuous at strict positive times, including both physical endpoints. -/
theorem conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s)
          (chemFluxMLifted p (D.u s)) z) y) q.2)
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1
  intro q hq
  let a : ℝ := q.1 / 2
  have ha : 0 < a := by dsimp [a]; linarith [hq.1.1]
  have haq : a < q.1 := by dsimp [a]; linarith [hq.1.1]
  have hstrip := conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn_after
    D hu₀_bound hu₀_meas ha
  have hqstrip : q ∈ Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.mem_prod.mpr ⟨⟨haq, hq.1.2⟩, hq.2⟩
  have hwithin := hstrip q hqstrip
  have hnear0 : Set.Ioi a ×ˢ Set.univ ∈ nhds q :=
    prod_mem_nhds (Ioi_mem_nhds haq) univ_mem
  have hlocal : Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1 ∈
      nhdsWithin q S := by
    have hinter := Filter.inter_mem (Filter.mem_inf_of_left hnear0)
      (self_mem_nhdsWithin (a := q) (s := S))
    refine Filter.mem_of_superset hinter ?_
    intro z hz
    exact Set.mem_prod.mpr ⟨⟨hz.1.1, hz.2.1.2⟩, hz.2.2⟩
  exact hwithin.mono_of_mem_nhdsWithin hlocal
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Hessian history of the faithful logistic Duhamel leg is jointly
continuous at strict positive times, including both physical endpoints. -/
theorem conjugateMildM_logisticDuhamel_secondDeriv_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s)
          (logisticLifted p (D.u s)) z) y) q.2)
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let F : ℝ → ℝ → ℝ := conjugateMildMLogisticConstCutoff D
  let CL : ℝ := D.M * (p.a + p.b * D.M ^ p.α)
  have hF_meas : Measurable (Function.uncurry F) := by
    simpa [F] using conjugateMildMLogisticConstCutoff_measurable D
  have hF_cont : ∀ s, Continuous (F s) := by
    simpa [F] using conjugateMildMLogisticConstCutoff_continuous D
  have hF_int : ∀ s, Integrable (F s) (intervalMeasure 1) := by
    simpa [F] using conjugateMildMLogisticConstCutoff_integrable D
  have hF_bound : ∀ s y, |F s y| ≤ CL := by
    simpa [F, CL] using conjugateMildMLogisticConstCutoff_bound D
  have hF_holder : ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ D.T →
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            |F s x - F s y| ≤ HQ * |x - y| ^ theta := by
    intro tau htau
    obtain ⟨HQ, hHQ, hraw⟩ :=
      conjugateMildM_logisticLifted_positiveTime_holder_uniform
        D hu₀_bound hu₀_meas htau
    refine ⟨(1 / 4 : ℝ), HQ, by norm_num, by norm_num, hHQ, ?_⟩
    intro s htaus hsT x hx y hy
    have hs0 : 0 < s := htau.trans_le htaus
    have hxIcc := Set.Ioo_subset_Icc_self hx
    have hyIcc := Set.Ioo_subset_Icc_self hy
    have hFx : F s x = logisticLifted p (D.u s) x := by
      dsimp [F, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs0, hsT⟩, constExtend_eq_lift_on_Icc hxIcc]
      rfl
    have hFy : F s y = logisticLifted p (D.u s) y := by
      dsimp [F, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs0, hsT⟩, constExtend_eq_lift_on_Icc hyIcc]
      rfl
    rw [hFx, hFy]
    exact hraw s htaus hsT x hx y hy
  have hbase :=
    intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
      D.hT hF_meas hF_cont hF_int hF_bound hF_holder
  refine hbase.congr ?_
  intro q hq
  apply intervalIntegral.integral_congr_ae
  rw [Set.uIoc_of_le hq.1.1.le]
  filter_upwards with s hs
  have hsT : s ≤ D.T := hs.2.trans hq.1.2.le
  have hspace :
      (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (F s) z) =
      (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s)
        (logisticLifted p (D.u s)) z) := by
    funext z
    have hFs : F s =
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) := by
      funext y
      dsimp [F, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs.1, hsT⟩]
    rw [hFs]
    exact semigroupOperator_constExtend_eq_lift
  rw [hspace]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful positive-time derivative representative is jointly
continuous in time and closed physical space.  Its construction uses only
the mild-solution data and the original datum's continuity, bound, and
measurability. -/
theorem conjugateMildMTimeDerivJointRep_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry (conjugateMildMTimeDerivJointRep D))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) :=
    Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1
  have hinit : ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
          (intervalDomainLift u₀) z) y) q.2) S := by
    apply (intervalFullSemigroupOperator_lift_secondDeriv_jointContinuousOn_Ioi_Icc
      hu₀_cont).mono
    intro q hq
    exact Set.mem_prod.mpr ⟨hq.1.1, hq.2⟩
  have hchemH :=
    conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hchemTrace :=
    conjugateMildMChemDivJointRep_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hlogH :=
    conjugateMildM_logisticDuhamel_secondDeriv_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hlogTrace :=
    conjugateMildM_logisticLifted_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hchi : ContinuousOn (fun _ : ℝ × ℝ ↦ (-p.χ₀)) S :=
    continuousOn_const
  have hsum :=
    (hinit.add (hchi.mul (hchemH.add hchemTrace))).add
      (hlogH.add hlogTrace)
  exact hsum
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The direct general-m mild derivative and its closed-space continuity form
the exact resolver-time datum needed by the elliptic series argument. -/
theorem conjugateMildM_resolverTimeFromJointUTData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ResolverTimeFromJointUTData D.T D.u
      (conjugateMildMTimeDerivJointRep D) := by
  refine
    { jointValue := conjugateMildM_jointValue_u D hu₀_bound hu₀_meas
      jointTimeDeriv :=
        conjugateMildMTimeDerivJointRep_jointContinuousOn
          D hu₀_cont hu₀_bound hu₀_meas
      positive := ?_
      hasTimeDeriv := ?_ }
  · intro t ht x hx
    simp only [intervalDomainLift, hx, dif_pos]
    exact D.hc.trans_le (D.hfloor t ht.1 ht.2.le ⟨x, hx⟩)
  · intro t ht x hx
    exact conjugateMildM_intervalDomainLift_hasDerivAt_time_Icc
      D hu₀_cont hu₀_bound hu₀_meas ht.1 ht.2 hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Assemble all seven classical-regularity atoms for the faithful general-m
mild solution. -/
theorem conjugateMildM_classicalRegularityAtoms
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    IntervalClassicalRegularityAtoms D.T D.u
      (coupledChemicalConcentration p D.u) := by
  let H := conjugateMildM_resolverTimeFromJointUTData
    D hu₀_cont hu₀_bound hu₀_meas
  have hvTime := H.coupledChemical_timeRegularity (p := p)
  refine
    { interiorC2 := conjugateMildM_coupled_interiorC2 D hu₀_bound hu₀_meas
      timeC1 := ?_
      jointTimeDeriv :=
        ⟨H.u_timeDeriv_jointContinuousOn_interior, hvTime.2.1⟩
      neumannLimits :=
        conjugateMildM_coupled_neumannLimits D hu₀_bound hu₀_meas
      closedC2 := conjugateMildM_coupled_closedC2 D hu₀_bound hu₀_meas
      closedJointTimeDeriv :=
        ⟨H.u_timeDeriv_jointContinuousOn_closed, hvTime.2.2⟩
      jointValue := conjugateMildM_coupled_jointValue D hu₀_bound hu₀_meas }
  intro X t ht
  have huTime := H.u_timeSlices X
  have hvTimeX := hvTime.1 X
  exact ⟨⟨huTime.1 t ht, hvTimeX.1 t ht⟩, ⟨huTime.2, hvTimeX.2⟩⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful positive-strip mild fixed point is a classical solution of
the published general-m parabolic-elliptic system. -/
theorem conjugateMildM_isPaper2ClassicalSolution
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    IsPaper2ClassicalSolution intervalDomainM p D.T D.u
      (coupledChemicalConcentration p D.u) := by
  let A := conjugateMildM_classicalRegularityAtoms
    D hu₀_cont hu₀_bound hu₀_meas
  have hpos : ∀ t x, 0 < t → t < D.T → 0 < D.u t x := by
    intro t x ht htT
    exact D.hc.trans_le (D.hfloor t ht htT.le x)
  refine IsPaper2ClassicalSolution.of_components D.hT
    (intervalDomainClassicalRegularity_of_atoms A) hpos ?_ ?_ ?_ ?_
  · intro t x ht htT
    exact coupledChemical_nonneg p
      (fun s hs hsT y ↦ (hpos s y hs hsT).le)
      (fun s hs hsT ↦ D.hcont s hs hsT.le) ht htT x
  · intro t x ht htT hx
    exact conjugateMildM_intervalDomainM_pde_u
      D hu₀_cont hu₀_bound hu₀_meas ht htT hx
  · intro t x ht htT hx
    exact coupledChemical_ellipticPDE_of_closedC2_neumann p hpos
      (fun s hs hsT ↦ (A.closedC2 s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.2)
      t x ht htT hx
  · intro t x ht htT hx
    exact coupledChemical_neumannBC_of_closedC2_neumann p hpos
      (fun s hs hsT ↦ (A.closedC2 s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.2)
      t x ht htT hx
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM positiveFloorPicardDataM_exists_uniform
  conjugateMildSolutionDataM_of_picardData)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The datum bound stored by the faithful positive-strip fixed point extends
to its zero extension on the real line. -/
theorem ConjugateMildSolutionDataM.lift_datum_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ y, |intervalDomainLift u₀ y| ≤ D.M := by
  intro y
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · simpa [intervalDomainLift, hy] using D.datum_bound ⟨y, hy⟩
  · simp [intervalDomainLift, hy, D.hM.le]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every faithful general-m mild datum produces its concrete classical
solution and initial trace. -/
theorem intervalDomainM_classicalSolution_of_mildData
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀_cont : Continuous u₀)
    (D : ConjugateMildSolutionDataM p u₀) :
    IsPaper2ClassicalSolution intervalDomainM p D.T D.u
        (Chemotaxis.IntervalCoupledRegularityBootstrap.coupledChemicalConcentration p D.u) ∧
      InitialTrace intervalDomainM u₀ D.u := by
  have hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1) :=
    Chemotaxis.IntervalDuhamelIntegrability.intervalDomainLift_aestronglyMeasurable_of_continuous
      hu₀_cont
  exact ⟨conjugateMildM_isPaper2ClassicalSolution
      D hu₀_cont
        (Chemotaxis.Paper2.ConjugateMildSolutionDataM.lift_datum_bound D) hu₀_meas,
    conjugateMildSolutionDataM_initialTrace p hu₀_cont D⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The same local construction has a lifespan depending only on a prescribed
positive strip.  This is the form needed by continuation. -/
theorem intervalDomainM_thresholdLocalExistence_positiveStrip_allExponents
    (p : CM2Params) :
    ∀ M c : ℝ, 0 < M → 0 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ w : intervalDomainPoint → ℝ,
        Continuous w →
        (∀ x, |w x| ≤ M) →
        (∀ x, c ≤ w x) →
        ∃ u v,
          IsPaper2ClassicalSolution intervalDomainM p δ u v ∧
          InitialTrace intervalDomainM w u := by
  intro M c hM hc
  obtain ⟨δ, hδ, hfactory⟩ :=
    positiveFloorPicardDataM_exists_uniform p M c hc
  refine ⟨δ, hδ, ?_⟩
  intro w hw hbound hfloor
  obtain ⟨P, hPT⟩ := hfactory w hw hbound hfloor
  let D := conjugateMildSolutionDataM_of_picardData hw P
  have H := intervalDomainM_classicalSolution_of_mildData p hw D
  have hDT : D.T = δ := by
    change P.T = δ
    exact hPT
  subst δ
  exact ⟨D.u,
    Chemotaxis.IntervalCoupledRegularityBootstrap.coupledChemicalConcentration p D.u,
    H⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Autonomy of the faithful general-`m` equation under a positive time
shift. -/
theorem classicalSolution_timeShiftM
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ0 : 0 < τ) (hτT : τ < T) :
    IsPaper2ClassicalSolution intervalDomainM p (T - τ)
      (fun t x => u (t + τ) x) (fun t x => v (t + τ) x) := by
  obtain ⟨_, hreg, hposu, hposv, hpdeu, hpdev, hneu⟩ := hsol
  refine IsPaper2ClassicalSolution.of_components (by linarith)
    (Chemotaxis.Paper2.TimeShift.regularityTimeShiftWorks hreg hτ0 hτT)
    ?_ ?_ ?_ ?_ ?_
  · intro t x ht0 htT
    exact hposu (t + τ) x (by linarith) (by linarith)
  · intro t x ht0 htT
    exact hposv (t + τ) x (by linarith) (by linarith)
  · intro t x ht0 htT hx
    have hpde := hpdeu (t + τ) x (by linarith) (by linarith) hx
    simp only [intervalDomainM] at hpde ⊢
    change deriv (fun s => u (s + τ) x) t = _
    rw [deriv_comp_add_const (f := fun s => u s x) (a := τ) t]
    exact hpde
  · intro t x ht0 htT hx
    exact hpdev (t + τ) x (by linarith) (by linarith) hx
  · intro t x ht0 htT hx
    exact hneu (t + τ) x (by linarith) (by linarith) hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every positive-time slice of a faithful solution is a paper-positive
datum. -/
theorem classicalSolution_slice_paperPositiveInitialDatumM
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    PaperPositiveInitialDatum intervalDomainM (u τ) := by
  have hcontOn :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol hτ
  have hcont : Continuous (u τ) := by
    have hcomp := hcontOn.comp_continuous continuous_subtype_val
      (fun x : intervalDomainPoint => x.2)
    exact hcomp.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hbdd :=
    Chemotaxis.Paper2.IntervalDomainM.solution_slice_abs_bddAbove hsol hτ
  refine ⟨⟨by exact hbdd, hcont⟩, ?_⟩
  have : CompactSpace intervalDomainPoint :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hne : (Set.univ : Set intervalDomainPoint).Nonempty :=
    ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMinOn hne hcont.continuousOn
  exact ⟨u τ x₀, hsol.u_pos_prime hτ.1 hτ.2,
    fun x => hx₀ (Set.mem_univ x)⟩
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1

theorem solution
    (p : CM2Params) (hm : 1 ≤ p.m)
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    {T : ℝ} (hT : 0 < T)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbdd : IsPaper2BoundedBefore intervalDomainM T u) :
    ReachablePastM p u₀ T := by
  obtain ⟨c, hc, hpersist⟩ := minimumPersistenceM_of_bounded hm hsol hbdd
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨B₀, hB₀⟩ := hu₀.admissible.1
  obtain ⟨η, hη, hηu₀⟩ := hu₀.floor
  let c' : ℝ := min c η
  have hc' : 0 < c' := lt_min hc hη
  let M : ℝ := max (max B B₀) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu₀_bound : ∀ x, |u₀ x| ≤ M := by
    intro x
    exact (hB₀ (Set.mem_range_self x)).trans
      ((le_max_right B B₀).trans (le_max_left _ _))
  have hu₀_floor : ∀ x, c' ≤ u₀ x := fun x =>
    (min_le_right c η).trans (hηu₀ x)
  have hslice_bound : ∀ t, 0 < t → t < T → ∀ x, |u t x| ≤ M := by
    intro t ht0 htT x
    have habs : |u t x| ≤ intervalDomainSupNorm (u t) :=
      le_csSup
        (Chemotaxis.Paper2.IntervalDomainM.solution_slice_abs_bddAbove
          hsol ⟨ht0, htT⟩)
        ⟨x, rfl⟩
    exact (habs.trans (hB t ht0 htT)).trans
      ((le_max_left B B₀).trans (le_max_left _ _))
  obtain ⟨δ, hδ, hfactory⟩ :=
    intervalDomainM_thresholdLocalExistence_positiveStrip_allExponents
      p M c' hM hc'
  by_cases hsmall : T ≤ δ / 2
  · obtain ⟨uw, vw, hsolw, htracew⟩ :=
      hfactory u₀ hu₀.admissible.2 hu₀_bound hu₀_floor
    exact ⟨δ, by linarith, hδ, uw, vw, hsolw, htracew⟩
  · push Not at hsmall
    let τ : ℝ := T - δ / 4
    have hτ0 : 0 < τ := by dsimp [τ]; linarith
    have hτT : τ < T := by dsimp [τ]; linarith
    have hτmem : τ ∈ Set.Ioo (0 : ℝ) T := ⟨hτ0, hτT⟩
    have hτpaper : PaperPositiveInitialDatum intervalDomainM (u τ) :=
      classicalSolution_slice_paperPositiveInitialDatumM hsol hτmem
    have hτfloor : ∀ x, c' ≤ u τ x := fun x =>
      (min_le_left c η).trans
        (hpersist τ (by dsimp [τ]; linarith) hτT x)
    obtain ⟨w, z, hsolw, htracew⟩ :=
      hfactory (u τ) hτpaper.admissible.2
        (hslice_bound τ hτ0 hτT) hτfloor
    have hshift := classicalSolution_timeShiftM hsol hτ0 hτT
    have hshiftTrace := timeShiftInitialTraceM hsol hτ0 hτT
    have huniq : IntervalMClassicalSolutionOverlapUniqueAt p (u τ) :=
      intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive hτpaper
    have hmin : min (T - τ) δ = T - τ := by
      rw [min_eq_left]
      dsimp [τ]
      linarith
    have hoverU : ∀ s, τ < s → s < T → ∀ x,
        u s x = w (s - τ) x := by
      intro s hsτ hsT x
      have hs := huniq
        { T_pos := by dsimp [τ]; linarith
          u := fun t x => u (t + τ) x
          v := fun t x => v (t + τ) x
          sol := hshift, trace := hshiftTrace }
        { T_pos := hδ, u := w, v := z, sol := hsolw, trace := htracew }
        (s - τ) (by linarith) (by rw [hmin]; linarith) x
      simpa using hs.1
    have hoverV : ∀ s, τ < s → s < T → ∀ x,
        v s x = z (s - τ) x := by
      intro s hsτ hsT x
      have hs := huniq
        { T_pos := by dsimp [τ]; linarith
          u := fun t x => u (t + τ) x
          v := fun t x => v (t + τ) x
          sol := hshift, trace := hshiftTrace }
        { T_pos := hδ, u := w, v := z, sol := hsolw, trace := htracew }
        (s - τ) (by linarith) (by rw [hmin]; linarith) x
      simpa using hs.2
    let T' : ℝ := T + δ / 2
    have hT' : 0 < T' := by dsimp [T']; linarith
    have hT'le : T' ≤ τ + δ := by dsimp [T', τ]; linarith
    have hsol' :=
      Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical.piecewiseClassicalWorksM
        p hT hδ hτ0 hτT hsol hsolw hoverU hoverV hT' hT'le
    have htrace' : InitialTrace intervalDomainM u₀
        (fun t x => if t < T then u t x else w (t - τ) x) := by
      intro ε hε
      obtain ⟨d, hd, htr⟩ := htrace ε hε
      refine ⟨min d T, lt_min hd hT, ?_⟩
      intro t ht0 htd
      have htT' : t < T := lt_of_lt_of_le htd (min_le_right _ _)
      have htd' : t < d := lt_of_lt_of_le htd (min_le_left _ _)
      have heq :
          (fun x => (if t < T then u t x else w (t - τ) x) - u₀ x) =
          (fun x => u t x - u₀ x) := by
        funext x
        rw [if_pos htT']
      simpa [intervalDomainM, heq] using htr t ht0 htd'
    exact ⟨T', by dsimp [T']; linarith, hT', _, _, hsol', htrace'⟩
