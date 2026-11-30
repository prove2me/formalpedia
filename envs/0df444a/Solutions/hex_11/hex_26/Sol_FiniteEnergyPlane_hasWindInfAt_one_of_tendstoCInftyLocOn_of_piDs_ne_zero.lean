-- Prove2me | solution 1 for FiniteEnergyPlane.hasWindInfAt_one_of_tendstoCInftyLocOn_of_piDs_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T12:40:26.254194+00:00
-- url     : https://prove2.me/submissions/28653fe8-1ff5-4554-928a-981f9a621ecd

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Theorems.hex_91.hex_fa.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_5e.hex_6f.Thm_FiniteEnergyPlane_continuousOn_piDs
import Theorems.hex_db.hex_c8.Thm_FiniteEnergyPlane_continuousAt_xiCoordC_prod
import Theorems.hex_53.hex_ef.Thm_FiniteEnergyPlane_exists_lipschitzOnWith_reeb
import Theorems.hex_ce.hex_e8.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.hex_a4.hex_5c.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.hex_99.hex_7f.Thm_FiniteEnergyPlane_hasWindInfAt_cylInf_of_hasLoopWind
import Theorems.hex_c2.hex_3a.Thm_FiniteEnergyPlane_exists_hasWindPi_of_nondegenerate
import Theorems.hex_68.hex_07.Thm_FiniteEnergyPlane_piDs_ne_zero_iff_dlambdaDensity_pos



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem fwa_proj_mem {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : H (proj H y) = 1 := by
  obtain ⟨r, ⟨hr0, hr1⟩, -⟩ := hH.2.1 y hy
  have e : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := ⟨r, hr0, hr1⟩
  unfold proj scaleToS
  rw [dif_pos e]
  exact (Classical.choose_spec e).2

theorem fwa_joint {Y : Type*} [NormedAddCommGroup Y] (F : ℕ → ℂ → Y) (f : ℂ → Y) (S : Set ℂ)
    (hS : TendstoUniformlyOn F f atTop S) (γ : ℝ → ℂ) (hγ : ∀ t, γ t ∈ S)
    (hfc : Continuous fun t => f (γ t)) (x : ℝ) :
    Tendsto (fun y : ℕ × ℝ => F y.1 (γ y.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f (γ x))) := by
  have h1 : TendstoUniformly (fun k t => F k (γ t)) (fun t => f (γ t)) atTop := by
    rw [← tendstoUniformlyOn_univ]
    have := hS.comp γ
    have e : γ ⁻¹' S = Set.univ := Set.eq_univ_of_forall hγ
    rw [e] at this
    exact this
  have h2 := tendstoLocallyUniformly_iff_forall_tendsto.1 h1.tendstoLocallyUniformly x
  have h3 : Tendsto (fun y : ℕ × ℝ => f (γ y.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f (γ x))) :=
    (hfc.tendsto x).comp tendsto_snd
  exact h3.congr_uniformity h2

theorem fwa_re_pos (a g : ℂ) (m : ℝ) (ha : m ≤ ‖a‖) (hd : ‖g - a‖ < m) :
    0 < (starRingEnd ℂ g * a).re := by
  set d := g - a with hd'
  have hg : g = a + d := by rw [hd']; ring
  have e : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e2 : (starRingEnd ℂ g * a).re = ‖a‖ ^ 2 + (starRingEnd ℂ d * a).re := by
    rw [hg, map_add, add_mul, e, Complex.add_re, Complex.ofReal_re]
  have h3 : |(starRingEnd ℂ d * a).re| ≤ ‖d‖ * ‖a‖ := by
    have := Complex.abs_re_le_norm (starRingEnd ℂ d * a)
    rwa [norm_mul, RCLike.norm_conj] at this
  rw [e2]
  have h4 := (abs_le.1 h3).1
  nlinarith [norm_nonneg a, norm_nonneg d]

theorem fwa_liouville_continuous : Continuous fun q : V 1 × V 1 => liouville q.1 q.2 := by
  simp only [liouville, omega0, dot]
  refine Continuous.div_const (continuous_finset_sum _ fun k _ => ?_) _
  refine Continuous.mul ?_ ((continuous_apply k).comp continuous_snd)
  simp only [j0]
  split_ifs
  · exact ((continuous_apply _).comp continuous_fst).neg
  · exact (continuous_apply _).comp continuous_fst

theorem fwa_xi_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {ι : Type*} (l : Filter ι)
    (X Y : V 1) (x y : ι → V 1) (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) (hX : H X = 1) :
    Tendsto (fun i => xiCoordC H (x i) (y i)) l (𝓝 (xiCoordC H X Y)) := by
  have hc : ContinuousAt (fun q : V 1 × V 1 => xiCoordC H q.1 q.2) (X, Y) :=
    continuousAt_xiCoordC_prod H hH hX
  exact Tendsto.comp (f := fun i => (x i, y i)) hc (hx.prodMk_nhds hy)

theorem fwa_piXi_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {ι : Type*} (l : Filter ι)
    (X D : V 1) (x d : ι → V 1) (hx : Tendsto x l (𝓝 X)) (hd : Tendsto d l (𝓝 D))
    (hS : ∀ i, x i ∈ energySurface H) (hX : H X = 1) :
    Tendsto (fun i => piXi H (x i) (d i)) l (𝓝 (piXi H X D)) := by
  obtain ⟨Lip, hLip⟩ := exists_lipschitzOnWith_reeb H hH
  have hcw : ContinuousWithinAt (reeb H) (energySurface H) X := hLip.continuousOn X hX
  have hin : Tendsto x l (𝓝[energySurface H] X) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall hS⟩
  have hreeb : Tendsto (fun i => reeb H (x i)) l (𝓝 (reeb H X)) := hcw.tendsto.comp hin
  have hLv : Tendsto (fun i => liouville (x i) (d i)) l (𝓝 (liouville X D)) :=
    Tendsto.comp (f := fun i => (x i, d i)) (fwa_liouville_continuous.tendsto (X, D))
      (hx.prodMk_nhds hd)
  exact hd.sub (hLv.smul hreeb)

theorem fwa_ccw_periodic (R : ℝ) : Function.Periodic (ccwLoop R) 1 := by
  intro t
  simp only [ccwLoop]
  congr 1
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem fwa_ccw_contDiff (R : ℝ) : ContDiff ℝ ∞ (ccwLoop R) := by
  unfold ccwLoop
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (Complex.contDiff_exp.comp (h1.mul contDiff_const))

theorem fwa_ccw_norm (s t : ℝ) (hs : 0 < s) : ‖ccwLoop s t‖ = s := by
  simp only [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]

theorem fwa_periodic_unif {F : Type*} [NormedAddCommGroup F] (f : ℕ → ℝ → F)
    (g : ℝ → F) (hf : ∀ k, Function.Periodic (f k) 1) (hg : Function.Periodic g 1)
    (h : TendstoUniformlyOn f g atTop (Set.Icc 0 1)) : TendstoUniformly f g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with k hk t
  have ht : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have e1 : f k t = f k (Int.fract t) := by
    rw [Int.fract, ← (hf k).sub_int_mul_eq ⌊t⌋, mul_one]
  have e2 : g t = g (Int.fract t) := by
    rw [Int.fract, ← hg.sub_int_mul_eq ⌊t⌋, mul_one]
  rw [e1, e2]
  exact hk _ ht

theorem fwa_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (U : Set X) :
    JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => g) g U := fun K _ _ m =>
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

/-- A tail of a `C^∞_loc`-convergent sequence converges on any smaller set. -/
theorem fwa_tail {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : ℕ → X → Y) (g : X → Y) (U U' : Set X)
    (hU : U' ⊆ U) (hf : JHolomorphic.TendstoCInftyLocOn f g U) (N : ℕ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => f (k + N)) g U' := by
  intro K hK hKc m
  have h := hf K (hK.trans hU) hKc m
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  exact (tendsto_add_atTop_nat N).eventually (h ε hε)

/-- `piDs` converges locally uniformly along a loop, for sequences smooth on an open set. -/
theorem fwa_tendsto_piDs (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hUo : IsOpen U)
    (w : ℂ → V 1) (hws : ContDiffOn ℝ ∞ w U) (hw0 : ∀ z ∈ U, w z ≠ 0) (u : ℕ → ℂ → V 1)
    (hus : ∀ k, ContDiffOn ℝ ∞ (u k) U) (hu0 : ∀ k, ∀ z ∈ U, u k z ≠ 0)
    (hconv : JHolomorphic.TendstoCInftyLocOn u w U)
    (L : ℝ → ℂ) (hLc : Continuous L) (S : Set ℂ) (hSc : IsCompact S) (hSU : S ⊆ U)
    (hLS : ∀ t, L t ∈ S) :
    TendstoLocallyUniformly (fun k t => piDs H (u k) (L t)) (fun t => piDs H w (L t)) atTop := by
  obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hLU : ∀ t, L t ∈ U := fun t => hSU (hLS t)
  have hcv : JHolomorphic.TendstoCInftyLocOn (fun k z => proj H (u k z)) (fun z => proj H (w z)) U :=
    tendstoCInftyLocOn_comp (X := ℂ) (Y := V 1) (Z := V 1) hUo
      (isOpen_ne : IsOpen {y : V 1 | y ≠ 0}) u w (fun _ => proj H) (proj H)
      hus hws (fun _ => hprojs) hprojs (fun j z hz => hu0 j z hz) (fun z hz => hw0 z hz) hconv
      (fwa_const _ _)
  have A₀ : TendstoUniformlyOn (fun k z => proj H (u k z)) (fun z => proj H (w z)) atTop S := by
    have h0 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (V 1)
      (fun _ => 0)).uniformContinuous.comp_tendstoUniformlyOn (hcv S hSU hSc 0)
    have h1 : TendstoUniformlyOn
        (fun k z => iteratedFDeriv ℝ 0 (fun z => proj H (u k z)) z (fun _ => 0))
        (fun z => iteratedFDeriv ℝ 0 (fun z => proj H (w z)) z (fun _ => 0)) atTop S := h0
    simpa only [iteratedFDeriv_zero_apply] using h1
  have A₁ : TendstoUniformlyOn (fun k z => fderiv ℝ (fun z => proj H (u k z)) z 1)
      (fun z => fderiv ℝ (fun z => proj H (w z)) z 1) atTop S := by
    have h0 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℂ) (V 1)
      (fun _ => 1)).uniformContinuous.comp_tendstoUniformlyOn (hcv S hSU hSc 1)
    have h1 : TendstoUniformlyOn
        (fun k z => iteratedFDeriv ℝ 1 (fun z => proj H (u k z)) z (fun _ => 1))
        (fun z => iteratedFDeriv ℝ 1 (fun z => proj H (w z)) z (fun _ => 1)) atTop S := h0
    simpa only [iteratedFDeriv_one_apply] using h1
  have hpc : ContDiffOn ℝ ∞ (fun z => proj H (w z)) U :=
    hprojs.comp hws (fun z hz => hw0 z hz)
  have hpLc : Continuous fun t => proj H (w (L t)) := hpc.continuousOn.comp_continuous hLc hLU
  have hdLc : Continuous fun t => fderiv ℝ (fun z => proj H (w z)) (L t) 1 :=
    ((hpc.continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply
      continuousOn_const).comp_continuous hLc hLU
  have hfc : Continuous fun t => piDs H w (L t) :=
    (continuousOn_piDs H hH _ hUo w hws hw0).comp_continuous hLc hLU
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have hx := fwa_joint (fun k z => proj H (u k z)) (fun z => proj H (w z)) S A₀ L hLS hpLc x
  have hd := fwa_joint (fun k z => fderiv ℝ (fun z => proj H (u k z)) z 1)
    (fun z => fderiv ℝ (fun z => proj H (w z)) z 1) S A₁ L hLS hdLc x
  have hXS : H (proj H (w (L x))) = 1 := fwa_proj_mem H hH _ (hw0 _ (hLU x))
  have hpi := fwa_piXi_tendsto H hH _ _ _ _ _ hx hd
    (fun y => fwa_proj_mem H hH _ (hu0 y.1 _ (hLU y.2))) hXS
  have hG := fwa_xi_tendsto H hH _ _ _ _ _ hx hpi hXS
  have hG' : Tendsto (fun y : ℕ × ℝ => piDs H (u y.1) (L y.2)) (atTop ×ˢ 𝓝 x)
      (𝓝 (piDs H w (L x))) := hG
  have hF : Tendsto (fun y : ℕ × ℝ => piDs H w (L y.2)) (atTop ×ˢ 𝓝 x) (𝓝 (piDs H w (L x))) :=
    (hfc.tendsto x).comp tendsto_snd
  exact (hF.prodMk_nhds hG').mono_right (nhds_le_uniformity _)

theorem hasWindInfAt_one_of_tendstoCInftyLocOn_of_piDs_ne_zero_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w) (P : ReebOrbit H)
    (hinf : IsNondegenerateEnd H w cylInf P 1)
    (hΓ : ∀ z ∈ Γ, ∃ Pz : ReebOrbit H, IsNondegenerateEnd H w (cylEndAt z) Pz (-1))
    (hpos : dlambdaEnergy H (↑Γ)ᶜ w ≠ 0)
    (f : ℕ → ℂ → V 1) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (ball 0 (r n))) (hf0 : ∀ n, ∀ z ∈ ball (0 : ℂ) (r n), f n z ≠ 0)
    (hpi : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) (r n), piDs H (f n) z ≠ 0)
    (hconv : JHolomorphic.TendstoCInftyLocOn f w (↑Γ)ᶜ) :
    HasWindInfAt H w cylInf 1 1 := by
  classical
  have hUo : IsOpen ((↑Γ)ᶜ : Set ℂ) := Γ.finite_toSet.isClosed.isOpen_compl
  -- `piDs` of the limit is not identically zero
  have hne : ∃ z ∉ Γ, piDs H w z ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hpos
    unfold dlambdaEnergy
    rw [setLIntegral_congr_fun (g := fun _ => 0) hUo.measurableSet ?_]
    · simp
    · intro z hz
      have hzΓ : z ∉ Γ := fun h => hz (Finset.mem_coe.2 h)
      refine ENNReal.ofReal_eq_zero.2 (not_lt.1 fun h => ?_)
      exact (piDs_ne_zero_iff_dlambdaDensity_pos H hH J hJ _ hUo w hw.2.1 hw.2.2.1 hz).2 h
        (hcon z hzΓ)
  obtain ⟨-, k, -, Z, hZ, -⟩ := exists_hasWindPi_of_nondegenerate H hH J hJ Γ w hw P hinf hΓ hne
  set R₁ : ℝ := 1 + ∑ z ∈ Z, ‖z‖ + ∑ z ∈ Γ, ‖z‖ with hR₁
  have hZs : 0 ≤ ∑ z ∈ Z, ‖z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΓs : 0 ≤ ∑ z ∈ Γ, ‖z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR₁1 : 1 ≤ R₁ := by linarith
  have hmem : ∀ z : ℂ, R₁ < ‖z‖ → z ∈ ((↑Γ)ᶜ : Set ℂ) := by
    intro z hz hzΓ
    have := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_coe.1 hzΓ)
    linarith
  have hzf : ∀ z : ℂ, R₁ < ‖z‖ → piDs H w z ≠ 0 := by
    intro z hz h0
    have hzZ := (hZ z).2 ⟨fun h => hmem z hz (Finset.mem_coe.2 h), h0⟩
    have h1 := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _) hzZ
    linarith
  have hk : ∀ ρ > R₁, HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0 := by
    intro ρ hρ
    have hρ0 : 0 < ρ := by linarith
    -- a tail of the sequence lives on a bounded open set around the circle
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hr.eventually (eventually_ge_atTop (ρ + 1))).and hpi)
    set U : Set ℂ := ball 0 (ρ + 1) ∩ ((↑Γ)ᶜ : Set ℂ) with hUdef
    have hU : IsOpen U := isOpen_ball.inter hUo
    have hUsub : ∀ k, U ⊆ ball 0 (r (k + N)) := fun k z hz =>
      mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz.1).trans_le (hN (k + N) (by omega)).1)
    set F : ℕ → ℂ → V 1 := fun k => f (k + N) with hFdef
    have hFc : JHolomorphic.TendstoCInftyLocOn F w U :=
      fwa_tail f w _ U Set.inter_subset_right hconv N
    set L : ℝ → ℂ := ccwLoop ρ with hL
    have hLc : Continuous L := (fwa_ccw_contDiff ρ).continuous
    have hLn : ∀ t, ‖L t‖ = ρ := fun t => fwa_ccw_norm ρ t hρ0
    have hSU : sphere (0 : ℂ) ρ ⊆ U := fun z hz => by
      have hz' := mem_sphere_zero_iff_norm.1 hz
      exact ⟨mem_ball_zero_iff.2 (by linarith), hmem z (by linarith)⟩
    have hLS : ∀ t, L t ∈ sphere (0 : ℂ) ρ := fun t => mem_sphere_zero_iff_norm.2 (hLn t)
    set g : ℕ → ℝ → ℂ := fun k t => piDs H (F k) (L t) with hg
    set fL : ℝ → ℂ := fun t => piDs H w (L t) with hfL
    have hfc : Continuous fL :=
      (continuousOn_piDs H hH _ hUo w hw.1 hw.2.1).comp_continuous hLc
        (fun t => hmem _ (by rw [hLn t]; exact hρ))
    have hfper : Function.Periodic fL 1 := fun t => by
      show piDs H w (ccwLoop ρ (t + 1)) = piDs H w (ccwLoop ρ t)
      rw [fwa_ccw_periodic ρ t]
    have hgper : ∀ k, Function.Periodic (g k) 1 := fun k t => by
      show piDs H (F k) (ccwLoop ρ (t + 1)) = piDs H (F k) (ccwLoop ρ t)
      rw [fwa_ccw_periodic ρ t]
    have hf0' : ∀ t, fL t ≠ 0 := fun t => hzf _ (by rw [hLn t]; exact hρ)
    have ghas : ∀ k, HasLoopWind (g k) 0 := by
      intro k
      have hrk := (hN (k + N) (by omega)).1
      have hball : closedBall (0 : ℂ) ρ ⊆ ball 0 (r (k + N)) :=
        closedBall_subset_ball (by linarith)
      have h := hasLoopWind_ccwLoop_eq_sum (piDs H (F k)) ∅ 0 ρ hρ0 (by simp)
        (by
          rw [Finset.coe_empty, Set.diff_empty]
          exact (continuousOn_piDs H hH _ isOpen_ball (F k) (hf (k + N)) (hf0 (k + N))).mono hball)
        (fun z hz => (hN (k + N) (by omega)).2 z (hball (by simpa using hz)))
        (fun _ => 0) (by simp)
      simpa only [zero_add, Finset.sum_empty] using h
    have hloc : TendstoLocallyUniformly g fL atTop :=
      fwa_tendsto_piDs H hH J hJ U hU w (hw.1.mono Set.inter_subset_right)
        (fun z hz => hw.2.1 z hz.2) F (fun k => (hf (k + N)).mono (hUsub k))
        (fun k z hz => hf0 (k + N) z (hUsub k hz)) hFc L hLc (sphere 0 ρ) (isCompact_sphere 0 ρ)
        hSU hLS
    have hunO : TendstoUniformlyOn g fL atTop (Set.Icc 0 1) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
        hloc.tendstoLocallyUniformlyOn
    have hun : TendstoUniformly g fL atTop := fwa_periodic_unif g fL hgper hfper hunO
    obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      ⟨0, by simp⟩ hfc.norm.continuousOn
    have hm : 0 < ‖fL t₀‖ := norm_pos_iff.2 (hf0' t₀)
    have hmin : ∀ t, ‖fL t₀‖ ≤ ‖fL t‖ := by
      intro t
      obtain ⟨y, hy, hyt⟩ := hfper.exists_mem_Ico₀ one_pos t
      rw [hyt]
      exact ht₀ ⟨hy.1, hy.2.le⟩
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformly_iff.1 hun _ hm).exists
    refine hasLoopWind_of_re_conj_mul_pos (ghas k) hfc hfper fun t => ?_
    refine fwa_re_pos _ _ _ (hmin t) ?_
    have := hk t
    rwa [dist_comm, dist_eq_norm] at this
  have := hasWindInfAt_cylInf_of_hasLoopWind H hH J hJ _ hUo w hw.1 hw.2.1 hw.2.2.1 R₁ hmem 0 hk
  simpa using this

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w) (P : ReebOrbit H)
    (hinf : IsNondegenerateEnd H w cylInf P 1)
    (hΓ : ∀ z ∈ Γ, ∃ Pz : ReebOrbit H, IsNondegenerateEnd H w (cylEndAt z) Pz (-1))
    (hpos : dlambdaEnergy H (↑Γ)ᶜ w ≠ 0)
    (f : ℕ → ℂ → V 1) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (ball 0 (r n))) (hf0 : ∀ n, ∀ z ∈ ball (0 : ℂ) (r n), f n z ≠ 0)
    (hpi : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) (r n), piDs H (f n) z ≠ 0)
    (hconv : JHolomorphic.TendstoCInftyLocOn f w (↑Γ)ᶜ) :
    HasWindInfAt H w cylInf 1 1 :=
  hasWindInfAt_one_of_tendstoCInftyLocOn_of_piDs_ne_zero_aux H hH J hJ Γ w hw P hinf hΓ hpos f r hr hf hf0 hpi hconv
