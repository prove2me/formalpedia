-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendsto_halfDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T08:43:50.149122+00:00
-- url     : https://prove2.me/submissions/b2672ca8-d77e-46e5-b3f1-2bd5020b6aa8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_14.hex_1e.Thm_FiniteEnergyPlane_exists_bounded_iteratedFDerivWithin_halfDisk
import Theorems.hex_c6.hex_5f.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.FDeriv.Analytic



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 1000000 in
theorem exists_subseq_tendsto_halfDisk_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → E, ContDiffOn ℝ ∞ v D ∧
      JHolomorphic.IsJHolomorphicOn J D₀ v ∧ Set.MapsTo v D K₀ ∧
      ∀ K ⊆ D, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
        (fun ν => iteratedFDerivWithin ℝ m (u (φ ν)) D) (iteratedFDerivWithin ℝ m v D) atTop K := by
  intro D D₀ hu hhol hmaps hbdry hC
  obtain ⟨N, hsm, hbd⟩ := exists_bounded_iteratedFDerivWithin_halfDisk J Jν O K₀ hJ hJν hconv L hL
    hK₀ hK₀O u hu hhol hmaps hbdry hC
  -- geometry of `D`
  have hDeq : D = ball (0 : ℂ) 1 ∩ {z | 0 ≤ z.im} := by
    ext z; simp [D, mem_ball_zero_iff]
  have hDconv : Convex ℝ D := by
    rw [hDeq]
    exact (convex_ball _ _).inter (convex_halfSpace_ge Complex.imLm.isLinear 0)
  have hD₀open : IsOpen D₀ :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hD₀D : D₀ ⊆ D := fun z hz => ⟨hz.1, hz.2.le⟩
  have hint : (interior D).Nonempty := by
    refine ⟨Complex.I / 2, interior_mono hD₀D (hD₀open.interior_eq.symm ▸ ?_)⟩
    refine ⟨?_, ?_⟩
    · simp [norm_div]; norm_num
    · simp
  -- every compact subset of `D` lies in some `‖z‖ ≤ r` with `r < 1`
  have hKr : ∀ K ⊆ D, IsCompact K → ∃ r < 1, ∀ z ∈ K, ‖z‖ ≤ r := by
    intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by norm_num, by simp⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖z₀‖, (hK hz₀).1, fun z hz => hmax hz⟩
  -- extraction from the tail
  set w : ℕ → ℂ → E := fun ν => u (ν + N) with hw
  have hwb : ∀ K ⊆ D, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (w ν) D x‖ ≤ M := by
    intro K hK hKc m
    obtain ⟨r, hr, hrK⟩ := hKr K hK hKc
    obtain ⟨M, hM⟩ := hbd r hr m
    exact ⟨M, fun ν x hx => hM (ν + N) (by omega) x (hK hx) (hrK x hx)⟩
  obtain ⟨ψ, hψ, v, hvs, hconvK⟩ := exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin hDconv hint
    w (fun ν => hsm (ν + N) (by omega)) hwb
  set φ : ℕ → ℕ := fun ν => ψ ν + N with hφ_def
  have hφ : StrictMono φ := fun a b hab => by simp only [φ]; have := hψ hab; omega
  have huD : ∀ ν, u (φ ν) = w (ψ ν) := fun ν => rfl
  -- pointwise convergence on `D`
  have hv : ∀ z ∈ D, Tendsto (fun ν => u (φ ν) z) atTop (𝓝 (v z)) := by
    intro z hz
    have h0 := (hconvK {z} (by simpa using hz) isCompact_singleton 0).tendsto_at (mem_singleton z)
    have := ((continuousMultilinearCurryFin0 ℝ ℂ E).continuous.tendsto _).comp h0
    simpa [Function.comp_def, continuousMultilinearCurryFin0_apply, iteratedFDerivWithin_zero_apply,
      huD] using this
  have hvK : Set.MapsTo v D K₀ := fun z hz =>
    hK₀.isClosed.mem_of_tendsto (hv z hz) (Eventually.of_forall fun ν => hmaps (φ ν) hz)
  refine ⟨φ, hφ, v, hvs, ?_, hvK, fun K hK hKc m => hconvK K hK hKc m⟩
  intro z hz
  have hDn : D ∈ 𝓝 z := mem_of_superset (hD₀open.mem_nhds hz) hD₀D
  have hdv : DifferentiableAt ℝ v z :=
    (hvs.differentiableOn (by simp)).differentiableAt hDn
  refine ⟨hdv, ?_⟩
  have hud : UniqueDiffWithinAt ℝ D z := uniqueDiffWithinAt_of_mem_nhds hDn
  have hD1 : Tendsto (fun ν => iteratedFDerivWithin ℝ 1 (u (φ ν)) D z) atTop
      (𝓝 (iteratedFDerivWithin ℝ 1 v D z)) :=
    (hconvK {z} (by simpa using hD₀D hz) isCompact_singleton 1).tendsto_at (mem_singleton z)
  have hd : ∀ y : ℂ, Tendsto (fun ν => fderiv ℝ (u (φ ν)) z y) atTop (𝓝 (fderiv ℝ v z y)) := by
    intro y
    have := ((continuous_eval_const (fun _ : Fin 1 => y)).tendsto _).comp hD1
    simpa [Function.comp_def, iteratedFDerivWithin_one_apply hud, fderivWithin_of_mem_nhds hDn]
      using this
  have hunif : TendstoUniformlyOn (fun ν => Jν (φ ν)) J atTop K₀ := by
    have h0 := hconv K₀ hK₀O hK₀ 0
    rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
    intro ε hε
    filter_upwards [hφ.tendsto_atTop.eventually (h0 ε hε)] with ν hν x hx
    have := hν x hx
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at this
    simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using this
  have hvz : v z ∈ K₀ := hvK (hD₀D hz)
  have hcont : ContinuousWithinAt J K₀ (v z) :=
    ((hJ.2.1.continuousOn).continuousAt (hJ.1.mem_nhds (hK₀O hvz))).continuousWithinAt
  have hin : Tendsto (fun ν => u (φ ν) z) atTop (𝓝[K₀] (v z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hv z (hD₀D hz), Eventually.of_forall fun ν => hmaps (φ ν) (hD₀D hz)⟩
  have hJt : Tendsto (fun ν => Jν (φ ν) (u (φ ν) z)) atTop (𝓝 (J (v z))) :=
    hunif.tendsto_comp hcont hin
  have hlim : Tendsto (fun ν => JHolomorphic.dbarJ (Jν (φ ν)) (u (φ ν)) z) atTop
      (𝓝 (JHolomorphic.dbarJ J v z)) :=
    (hd 1).add ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (hJt.prodMk_nhds (hd Complex.I)))
  have hzero : ∀ ν, JHolomorphic.dbarJ (Jν (φ ν)) (u (φ ν)) z = 0 := fun ν => (hhol (φ ν) z hz).2
  simp only [hzero] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → E, ContDiffOn ℝ ∞ v D ∧
      JHolomorphic.IsJHolomorphicOn J D₀ v ∧ Set.MapsTo v D K₀ ∧
      ∀ K ⊆ D, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
        (fun ν => iteratedFDerivWithin ℝ m (u (φ ν)) D) (iteratedFDerivWithin ℝ m v D) atTop K :=
  exists_subseq_tendsto_halfDisk_aux J Jν O K₀ hJ hJν hconv L hL hK₀ hK₀O u
