-- Prove2me | solution 1 for FiniteEnergyPlane.exists_halfPlane_limit_of_gradNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T21:15:19.904429+00:00
-- url     : https://prove2.me/submissions/48bab1a6-fef7-48ad-bbb3-d6fe3e7783f9

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_4e.hex_a8.Thm_FiniteEnergyPlane_exists_subseq_tendsto_halfPlane_of_gradNorm_le
import Theorems.hex_3d.hex_ed.Thm_FiniteEnergyPlane_lintegral_energyDensity_le_liminf
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_halfPlane_limit_of_gradNorm_le_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (C : ℝ) (hC : ∀ k, energy H {z | 0 < z.im ∧ ‖z‖ < R k} (v k) ≤ ENNReal.ofReal C)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (D : ℝ) (p : ℕ → ℂ) (hp : ∀ k, 0 < (p k).im ∧ ‖p k‖ ≤ D)
    (δ : ℝ) (hδ : 0 < δ) (hp1 : ∀ k, δ ≤ gradNorm H (v k) (p k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w ∧
      energy H {z | 0 < z.im} w ≤ ENNReal.ofReal C ∧ (∀ x : ℝ, w x ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ 2) ∧
      (∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) ∧
      (∀ r : ℝ, dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} w ≤
        liminf (fun j => dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} (v (φ j))) atTop) ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q →
        TendstoUniformlyOn (fun j => v (φ j)) w atTop Q := by
  obtain ⟨-, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  obtain ⟨φ, hφ, w, hwsm, hw0, hwhol, hconv⟩ :=
    exists_subseq_tendsto_halfPlane_of_gradNorm_le H hH J hJ e ρ he K hK hKρ hK₀ v R hR hv hv₀
      hhol hb hgrad
  have hRφ : Tendsto (fun j => R (φ j)) atTop atTop := hR.comp hφ.tendsto_atTop
  -- sets
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hWo : ∀ r : ℝ, IsOpen {z : ℂ | 0 < z.im ∧ ‖z‖ < r} := fun r =>
    hopen.and (isOpen_lt continuous_norm continuous_const)
  have hHcn : ∀ z : ℂ, 0 < z.im → {z : ℂ | 0 ≤ z.im} ∈ 𝓝 z := fun z hz =>
    Filter.mem_of_superset (hopen.mem_nhds hz) fun x (hx : 0 < x.im) => (le_of_lt hx : 0 ≤ x.im)
  have hHc : UniqueDiffOn ℝ {z : ℂ | 0 ≤ z.im} :=
    uniqueDiffOn_convex (convex_halfSpace_im_ge 0)
      ⟨Complex.I, mem_interior_iff_mem_nhds.2 (hHcn _ (by simp))⟩
  -- uniform convergence of values and first derivatives
  have hU0 : ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q →
      TendstoUniformlyOn (fun j => v (φ j)) w atTop Q := by
    intro Q hQ hQc
    have h := (continuousMultilinearCurryFin0 ℝ ℂ (V 1)).isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hconv Q hQ hQc 0)
    simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h
  have hU1 : ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q →
      TendstoUniformlyOn (fun j => fderivWithin ℝ (v (φ j)) {z : ℂ | 0 ≤ z.im})
        (fderivWithin ℝ w {z : ℂ | 0 ≤ z.im}) atTop Q := by
    intro Q hQ hQc
    have h := (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hconv Q hQ hQc 1)
    have key : ∀ f : ℂ → V 1, ∀ x ∈ Q, continuousMultilinearCurryFin1 ℝ ℂ (V 1)
        (iteratedFDerivWithin ℝ 1 f {z : ℂ | 0 ≤ z.im} x) = fderivWithin ℝ f {z : ℂ | 0 ≤ z.im} x := by
      intro f x hx
      ext y
      rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply (hHc x (hQ hx))]
      rfl
    exact (h.congr (Eventually.of_forall fun j x hx => key _ x hx)).congr_right
      fun x hx => key w x hx
  -- pointwise convergence at interior points
  have hpt : ∀ z : ℂ, 0 < z.im → Tendsto (fun j => v (φ j) z) atTop (𝓝 (w z)) ∧
      Tendsto (fun j => fderiv ℝ (v (φ j)) z) atTop (𝓝 (fderiv ℝ w z)) := by
    intro z hz
    have hzs : ({z} : Set ℂ) ⊆ {z : ℂ | 0 ≤ z.im} := Set.singleton_subset_iff.2 hz.le
    refine ⟨(hU0 _ hzs isCompact_singleton).tendsto_at rfl, ?_⟩
    have := (hU1 _ hzs isCompact_singleton).tendsto_at (Set.mem_singleton z)
    simpa only [fderivWithin_of_mem_nhds (hHcn z hz)] using this
  -- differentiability
  have hdiff : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → DifferentiableAt ℝ (v k) z := by
    intro k z hz hzR
    refine ((hv k).differentiableOn (by simp) z ⟨hz.le, hzR⟩).differentiableAt ?_
    exact Filter.mem_of_superset ((hWo (R k)).mem_nhds ⟨hz, hzR⟩) fun x hx => ⟨hx.1.le, hx.2⟩
  have hwd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ w z := fun z hz =>
    (hwsm.differentiableOn (by simp) z hz.le).differentiableAt (hHcn z hz)
  -- the gradient norm as a continuous function of the value and the derivative
  set O : Set (V 1) := {y | y ≠ 0} with hO
  have hOo : IsOpen O := isOpen_ne
  have haCd : ∀ y : V 1, y ≠ 0 → DifferentiableAt ℝ (aCoord H) y := fun y hy =>
    (haCs.differentiableOn (by simp) y hy).differentiableAt (hOo.mem_nhds hy)
  have hprd : ∀ y : V 1, y ≠ 0 → DifferentiableAt ℝ (proj H) y := fun y hy =>
    (hprojs.differentiableOn (by simp) y hy).differentiableAt (hOo.mem_nhds hy)
  have hgN : ∀ u : ℂ → V 1, ∀ z, DifferentiableAt ℝ u z → u z ≠ 0 →
      gradNorm H u z = ‖(fderiv ℝ (aCoord H) (u z)).comp (fderiv ℝ u z)‖ +
        ‖(fderiv ℝ (proj H) (u z)).comp (fderiv ℝ u z)‖ := by
    intro u z hu hne
    unfold gradNorm
    rw [show (fun z => aCoord H (u z)) = aCoord H ∘ u from rfl,
      show (fun z => proj H (u z)) = proj H ∘ u from rfl,
      fderiv_comp z (haCd _ hne) hu, fderiv_comp z (hprd _ hne) hu]
  have hcompc : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X],
      Continuous fun q : (V 1 →L[ℝ] X) × (ℂ →L[ℝ] V 1) => q.1.comp q.2 :=
    fun {X} _ _ => isBoundedBilinearMap_comp.continuous
  have hGlim : ∀ y : V 1, y ≠ 0 → ∀ (L : ℂ →L[ℝ] V 1) (yj : ℕ → V 1) (Lj : ℕ → ℂ →L[ℝ] V 1),
      Tendsto yj atTop (𝓝 y) → Tendsto Lj atTop (𝓝 L) →
      Tendsto (fun j => ‖(fderiv ℝ (aCoord H) (yj j)).comp (Lj j)‖ +
        ‖(fderiv ℝ (proj H) (yj j)).comp (Lj j)‖) atTop
        (𝓝 (‖(fderiv ℝ (aCoord H) y).comp L‖ + ‖(fderiv ℝ (proj H) y).comp L‖)) := by
    intro y hy L yj Lj hyj hLj
    have hcA : ContinuousAt (fderiv ℝ (aCoord H)) y :=
      (haCs.continuousOn_fderiv_of_isOpen hOo (by simp)).continuousAt (hOo.mem_nhds hy)
    have hcP : ContinuousAt (fderiv ℝ (proj H)) y :=
      (hprojs.continuousOn_fderiv_of_isOpen hOo (by simp)).continuousAt (hOo.mem_nhds hy)
    have tA := ((hcompc.tendsto _).comp ((hcA.tendsto.comp hyj).prodMk_nhds hLj)).norm
    have tP := ((hcompc.tendsto _).comp ((hcP.tendsto.comp hyj).prodMk_nhds hLj)).norm
    exact tA.add tP
  -- |∇w| ≤ 2
  have hgw : ∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ 2 := by
    intro z hz
    have hlim := hGlim (w z) (hw0 z hz.le) (fderiv ℝ w z) _ _ (hpt z hz).1 (hpt z hz).2
    rw [← hgN w z (hwd z hz) (hw0 z hz.le)] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [hRφ.eventually (eventually_gt_atTop ‖z‖)] with j hj
    rw [← hgN _ z (hdiff _ z hz hj) (hv₀ _ z hz.le hj)]
    exact hgrad _ z hz hj
  -- boundary values
  have hbd : ∀ x : ℝ, w x ∈ e '' K := by
    intro x
    have hcl : IsClosed (e '' K) := (hK.image he.1.continuous).isClosed
    have hxs : ({(x : ℂ)} : Set ℂ) ⊆ {z : ℂ | 0 ≤ z.im} :=
      Set.singleton_subset_iff.2 (by simp)
    refine hcl.mem_of_tendsto ((hU0 _ hxs isCompact_singleton).tendsto_at rfl) ?_
    filter_upwards [hRφ.eventually (eventually_gt_atTop |x|)] with j hj
    exact hb _ x hj
  -- nonconstancy
  have hnc : ∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂ := by
    by_contra hcon
    push_neg at hcon
    have hI : 0 < Complex.I.im := by simp
    set c := w Complex.I with hc
    have heq : Set.EqOn w (fun _ => c) {z : ℂ | 0 ≤ z.im} :=
      Set.EqOn.of_subset_closure (fun z hz => hcon z _ hz hI) hwsm.continuousOn continuousOn_const
        (fun z (hz : 0 < z.im) => (le_of_lt hz : 0 ≤ z.im)) (Complex.closure_setOfPred_lt_im 0).ge
    have hfd0 : ∀ z ∈ {z : ℂ | 0 ≤ z.im}, fderivWithin ℝ w {z : ℂ | 0 ≤ z.im} z = 0 := by
      intro z hz
      rw [fderivWithin_congr heq (heq hz)]
      exact fderivWithin_const_apply c
    set Q : Set ℂ := closedBall 0 D ∩ {z : ℂ | 0 ≤ z.im} with hQdef
    have hQ : Q ⊆ {z : ℂ | 0 ≤ z.im} := Set.inter_subset_right
    have hQc : IsCompact Q :=
      (isCompact_closedBall 0 D).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hpQ : ∀ k, p k ∈ Q := fun k => ⟨mem_closedBall_zero_iff.2 (hp k).2, (hp k).1.le⟩
    have hy : Tendsto (fun j => v (φ j) (p (φ j))) atTop (𝓝 c) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hU0 Q hQ hQc) ε hε] with j hj
      have h1 := hj _ (hpQ (φ j))
      have hwx : w (p (φ j)) = c := heq (hpQ _).2
      rwa [hwx, dist_comm] at h1
    have hL : Tendsto (fun j => fderiv ℝ (v (φ j)) (p (φ j))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hU1 Q hQ hQc) ε hε] with j hj
      have h1 := hj _ (hpQ (φ j))
      rwa [hfd0 _ (hpQ _).2, fderivWithin_of_mem_nhds (hHcn _ (hp _).1), dist_comm] at h1
    have hlim := hGlim c (hw0 _ hI.le) 0 _ _ hy hL
    simp only [ContinuousLinearMap.comp_zero, norm_zero, add_zero] at hlim
    have h2 := ge_of_tendsto hlim (by
      filter_upwards [hRφ.eventually (eventually_gt_atTop D)] with j hj
      have hpR : ‖p (φ j)‖ < R (φ j) := lt_of_le_of_lt (hp _).2 hj
      rw [← hgN _ _ (hdiff _ _ (hp _).1 hpR) (hv₀ _ _ (hp _).1.le hpR)]
      exact hp1 _)
    linarith
  -- Fatou on half-disks
  have hball : ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → ∀ r : ℝ,
      ∫⁻ z in {z : ℂ | 0 < z.im ∧ ‖z‖ < r}, ENNReal.ofReal (energyDensity H ψ w z) ≤
        liminf (fun j => ∫⁻ z in {z : ℂ | 0 < z.im ∧ ‖z‖ < r},
          ENNReal.ofReal (energyDensity H ψ (v (φ j)) z)) atTop := by
    intro ψ hψ r
    refine lintegral_energyDensity_le_liminf H hH J hJ _ (hWo r) (fun j => v (φ j)) w ?_
      ((hwsm.of_le (by simp)).mono fun z hz => hz.1.le) (fun z hz => hw0 z hz.1.le)
      (fun z hz => hpt z hz.1) ψ hψ
    filter_upwards [hRφ.eventually (eventually_gt_atTop r)] with j hj
    exact ⟨((hv _).of_le (by simp)).mono fun z hz => ⟨hz.1.le, hz.2.trans hj⟩,
      fun z hz => hv₀ _ z hz.1.le (hz.2.trans hj)⟩
  -- exhaustion of the half-plane
  have hexh : ∀ f : ℂ → ℝ≥0∞, Tendsto (fun N : ℕ => ∫⁻ z in {z : ℂ | 0 < z.im ∧ ‖z‖ < N}, f z)
      atTop (𝓝 (∫⁻ z in {z : ℂ | 0 < z.im}, f z)) := by
    intro f
    set μ := volume.withDensity f with hμ
    have hmono : Monotone (fun N : ℕ => {z : ℂ | 0 < z.im ∧ ‖z‖ < N}) :=
      fun i j hij z hz => ⟨hz.1, lt_of_lt_of_le hz.2 (by exact_mod_cast hij)⟩
    have hU : (⋃ N : ℕ, {z : ℂ | 0 < z.im ∧ ‖z‖ < N}) = {z : ℂ | 0 < z.im} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨N, hN⟩
        exact hN.1
      · intro hx
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        exact ⟨N, hx, hN⟩
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU, hμ, withDensity_apply _ hopen.measurableSet] at h
    refine h.congr fun N => ?_
    simp only [Function.comp_apply, withDensity_apply _ (hWo N).measurableSet]
  have hEw : energy H {z | 0 < z.im} w ≤ ENNReal.ofReal C := by
    refine iSup₂_le fun ψ hψ => ?_
    refine le_of_tendsto' (hexh _) fun N => ?_
    refine (hball ψ (hψ.1.of_le (by simp)) N).trans (liminf_le_of_frequently_le ?_)
    refine Eventually.frequently ?_
    filter_upwards [hRφ.eventually (eventually_gt_atTop (N : ℝ))] with j hj
    calc ∫⁻ z in {z : ℂ | 0 < z.im ∧ ‖z‖ < N}, ENNReal.ofReal (energyDensity H ψ (v (φ j)) z)
        ≤ ∫⁻ z in {z : ℂ | 0 < z.im ∧ ‖z‖ < R (φ j)},
            ENNReal.ofReal (energyDensity H ψ (v (φ j)) z) :=
          lintegral_mono_set fun z hz => ⟨hz.1, hz.2.trans hj⟩
      _ ≤ energy H {z | 0 < z.im ∧ ‖z‖ < R (φ j)} (v (φ j)) :=
          le_iSup₂ (f := fun (ψ : ℝ → ℝ) (_ : Admissible ψ) =>
            ∫⁻ z in {z : ℂ | 0 < z.im ∧ ‖z‖ < R (φ j)},
              ENNReal.ofReal (energyDensity H ψ (v (φ j)) z)) ψ hψ
      _ ≤ ENNReal.ofReal C := hC _
  have hd1 : ∀ (u : ℂ → V 1) z,
      energyDensity H (fun _ => (1 : ℝ)) u z = dlambdaDensity H u z := by
    intro u z
    simp [energyDensity, dlambdaDensity]
  refine ⟨φ, hφ, w, hwsm, hw0, hwhol, hEw, hbd, hgw, hnc, fun r => ?_, hU0⟩
  have := hball (fun _ => 1) contDiff_const r
  simp only [hd1] at this
  exact this

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (C : ℝ) (hC : ∀ k, energy H {z | 0 < z.im ∧ ‖z‖ < R k} (v k) ≤ ENNReal.ofReal C)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (D : ℝ) (p : ℕ → ℂ) (hp : ∀ k, 0 < (p k).im ∧ ‖p k‖ ≤ D)
    (δ : ℝ) (hδ : 0 < δ) (hp1 : ∀ k, δ ≤ gradNorm H (v k) (p k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w ∧
      energy H {z | 0 < z.im} w ≤ ENNReal.ofReal C ∧ (∀ x : ℝ, w x ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ 2) ∧
      (∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) ∧
      (∀ r : ℝ, dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} w ≤
        liminf (fun j => dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} (v (φ j))) atTop) ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q →
        TendstoUniformlyOn (fun j => v (φ j)) w atTop Q :=
  exists_halfPlane_limit_of_gradNorm_le_aux H hH J hJ e ρ he K hK hKρ hK₀ v R hR hv hv₀ hhol hb C hC hgrad D p hp δ hδ hp1
