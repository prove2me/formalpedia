-- Prove2me | solution 1 for FiniteEnergyPlane.tendsto_fderivWithin_closedBall_of_totallyReal_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T06:40:20.647368+00:00
-- url     : https://prove2.me/submissions/39845f6f-e129-420b-ad9e-c060633b04ec

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Theorems.hex_bf.hex_50.Thm_FiniteEnergyPlane_exists_straighteningChart_of_injective_fderiv
import Theorems.hex_bc.hex_de.Thm_FiniteEnergyPlane_isAlmostComplexOn_pullback_of_bijective_fderiv
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_0b.hex_7f.Thm_FiniteEnergyPlane_exists_halfDisk_coordinate_of_mem_sphere
import Theorems.hex_36.hex_be.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_pullback_of_bijective_fderiv
import Theorems.hex_ae.hex_63.Thm_FiniteEnergyPlane_tendstoUniformlyOn_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.HeineCantor



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The half-disk `{|z| < 1, Im z ≥ 0}`. -/
abbrev aprD : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}

abbrev aprD0 : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}

theorem aprD0_open : IsOpen aprD0 :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem aprD_convex : Convex ℝ aprD := by
  have h1 : aprD = ball (0 : ℂ) 1 ∩ {z | 0 ≤ z.im} := by
    ext z; simp [aprD]
  rw [h1]
  exact (convex_ball _ _).inter (convex_halfSpace_ge Complex.imLm.isLinear 0)

theorem aprD_unique : UniqueDiffOn ℝ aprD := by
  refine uniqueDiffOn_convex aprD_convex ⟨Complex.I / 2, ?_⟩
  refine mem_interior.2 ⟨aprD0, fun z hz => ⟨hz.1, hz.2.le⟩, aprD0_open, ?_, ?_⟩
  · simp; norm_num
  · simp

theorem aprD0_nhds {z : ℂ} (hz : z ∈ aprD0) : aprD ∈ 𝓝 z :=
  Filter.mem_of_superset (aprD0_open.mem_nhds hz) fun _ hx => ⟨hx.1, hx.2.le⟩

theorem apr_hasFDerivAt_affine (a : ℂ) (c : ℝ) (ζ : ℂ) :
    HasFDerivAt (fun ζ : ℂ => a + (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
  have h1 : HasFDerivAt (fun ζ : ℂ => (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have e : (fun ζ : ℂ => (c : ℂ) * ζ) = fun ζ => c • ζ := by
      funext w; simp [Complex.real_smul]
    rw [e]
    exact (hasFDerivAt_id ζ).const_smul c
  simpa using h1.const_add a

theorem apr_fderivWithin_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (a : ℂ) (c : ℝ) (S T : Set ℂ) (hS : UniqueDiffOn ℝ S) (ζ : ℂ) (hζ : ζ ∈ S)
    (hm : MapsTo (fun ζ : ℂ => a + (c : ℂ) * ζ) S T)
    (hf : DifferentiableWithinAt ℝ f T (a + (c : ℂ) * ζ)) :
    fderivWithin ℝ (fun ζ => f (a + (c : ℂ) * ζ)) S ζ =
      c • fderivWithin ℝ f T (a + (c : ℂ) * ζ) := by
  have h := hf.hasFDerivWithinAt.comp ζ (apr_hasFDerivAt_affine a c ζ).hasFDerivWithinAt hm
  rw [show (fun ζ => f (a + (c : ℂ) * ζ)) = f ∘ (fun ζ => a + (c : ℂ) * ζ) from rfl,
    h.fderivWithin (hS ζ hζ)]
  ext v
  simp

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem aprd_unique_closedBall : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩

theorem aprd_joint {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] (G : ℕ → X → Y)
    (G₀ : X → Y) (S : Set X) (x : X) (hx : x ∈ S) (h : TendstoUniformlyOn G G₀ atTop S)
    (hc : ContinuousWithinAt G₀ S x) :
    Tendsto (fun q : ℕ × X => G q.1 q.2) (atTop ×ˢ 𝓝[S] x) (𝓝 (G₀ x)) := by
  rw [Metric.tendsto_nhds]
  intro e he
  have h1 := Metric.tendstoUniformlyOn_iff.1 h (e / 2) (half_pos he)
  have h2 := (Metric.tendsto_nhds.1 hc (e / 2) (half_pos he)).and self_mem_nhdsWithin
  filter_upwards [prod_mem_prod h1 h2] with q hq
  have h3 := hq.1 q.2 hq.2.2
  have h4 := hq.2.1
  have := dist_triangle_left (G q.1 q.2) (G₀ x) (G₀ q.2)
  linarith

theorem aprd_clm_comp {ι X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {l : Filter ι} {a : ι → Y →L[ℝ] Z} {b : ι → X →L[ℝ] Y} {a₀ : Y →L[ℝ] Z} {b₀ : X →L[ℝ] Y}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i => (a i).comp (b i)) l (𝓝 (a₀.comp b₀)) :=
  ((continuous_fst.clm_comp continuous_snd).tendsto (a₀, b₀)).comp (ha.prodMk_nhds hb)

set_option maxHeartbeats 800000 in
theorem tendsto_fderivWithin_closedBall_of_totallyReal_boundary_aux {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (htr : ∀ y ∈ U, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℂ → E) (v : ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (closedBall 0 1 ∩ ball z₀ δ))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) (ball 0 1 ∩ ball z₀ δ) (u ν))
    (hb : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₀ δ, u ν z ∈ f '' K)
    (hv : ContinuousOn v (closedBall 0 1 ∩ ball z₀ δ))
    (hvO : v z₀ ∈ O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1 ∩ ball z₀ δ)) :
    ContDiffWithinAt ℝ ∞ v (closedBall 0 1) z₀ ∧
      Tendsto (fun q : ℕ × ℂ => fderivWithin ℝ (u q.1) (closedBall 0 1) q.2)
        (atTop ×ˢ 𝓝[closedBall 0 1] z₀) (𝓝 (fderivWithin ℝ v (closedBall 0 1) z₀)) := by
  haveI := FiniteDimensional.proper ℝ E
  have hz₀B : z₀ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz₀
  have hz₀D : z₀ ∈ closedBall (0 : ℂ) 1 ∩ ball z₀ δ := ⟨hz₀B, mem_ball_self hδ⟩
  have h1inf : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  ---------------------------------------------------------------- chart at `v z₀`
  have hfKc : IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKU)
  have hvK : v z₀ ∈ f '' K := hfKc.isClosed.mem_of_tendsto (hlim.tendsto_at hz₀D)
    (Eventually.of_forall fun ν => hb ν z₀ ⟨hz₀, mem_ball_self hδ⟩)
  obtain ⟨y₀, hy₀K, hfy₀⟩ := hvK
  have hy₀U : y₀ ∈ U := hKU hy₀K
  obtain ⟨A, Φ, Ψ, S, T, -, hSo, hTo, hy₀S, hΦs, hΨs, hΦST, hΨTS, hΨΦ, hΦΨ, hbijΦ, hAy⟩ :=
    exists_straighteningChart_of_injective_fderiv f U hU hf y₀ hy₀U (hfimm y₀ hy₀U)
  have hv1T : v z₀ ∈ T := by
    rw [← hfy₀, ← (hAy y₀ hy₀S).2.1]; exact hΦST hy₀S
  set O' : Set E := S ∩ Φ ⁻¹' O with hO'def
  have hO'o : IsOpen O' := hΦs.continuousOn.isOpen_inter_preimage hSo hJ.1
  have hΦO' : ContDiffOn ℝ ∞ Φ O' := hΦs.mono inter_subset_left
  have hΦm : MapsTo Φ O' O := fun x hx => hx.2
  have hbij' : ∀ p ∈ O', Function.Bijective (fderiv ℝ Φ p) := fun p hp => hbijΦ p hp.1
  obtain ⟨hJ', -, hcomplT⟩ :=
    isAlmostComplexOn_pullback_of_bijective_fderiv J O hJ Φ O' hO'o hΦO' hΦm hbij'
  have hJν' := fun ν => isAlmostComplexOn_pullback_of_bijective_fderiv (Jν ν) O (hJν ν) Φ O' hO'o
    hΦO' hΦm hbij'
  have hconv' := tendstoCInftyLocOn_pullback_of_bijective_fderiv J Jν O hJ.1 hJ.2.1
    (fun ν => (hJν ν).2.1) hconv Φ O' hO'o hΦO' hΦm hbij'
  set L : Submodule ℝ E := LinearMap.range (A : F →ₗ[ℝ] E) with hLdef
  have hL : ∀ x ∈ O', x ∈ L → IsCompl L (L.map
      (((fderiv ℝ Φ x).inverse.comp ((J (Φ x)).comp (fderiv ℝ Φ x)) : E →L[ℝ] E) : E →ₗ[ℝ] E)) := by
    rintro x hx ⟨y, rfl⟩
    obtain ⟨hyU, hΦy, hdΦy⟩ := hAy y hx.1
    have hmap : L.map (fderiv ℝ Φ (A y) : E →ₗ[ℝ] E) =
        LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E) := by
      rw [hLdef, ← LinearMap.range_comp, ← hdΦy]
      rfl
    exact hcomplT (A y) hx L (by rw [hmap, hΦy]; exact htr y hyU)
  ---------------------------------------------------------------- neighbourhood of `v z₀`
  set K' : Set F := K ∩ (A ⁻¹' S)ᶜ with hK'def
  have hK'c : IsCompact K' := hK.inter_right (hSo.preimage A.continuous).isClosed_compl
  have hfK'c : IsCompact (f '' K') :=
    hK'c.image_of_continuousOn (hf.continuousOn.mono fun y hy => hKU hy.1)
  have hv1K' : v z₀ ∉ f '' K' := by
    rintro ⟨y, hy, hyv⟩
    have : y = y₀ := hfinj (hKU hy.1) hy₀U (hyv.trans hfy₀.symm)
    exact hy.2 (this ▸ hy₀S)
  obtain ⟨ε₀, hε₀, hεN⟩ := Metric.isOpen_iff.1
    (hfK'c.isClosed.isOpen_compl.inter (hTo.inter hJ.1)) (v z₀) ⟨hv1K', hv1T, hvO⟩
  set ε : ℝ := ε₀ / 2 with hεdef
  have hε : 0 < ε := half_pos hε₀
  set Q : Set E := closedBall (v z₀) ε with hQdef
  have hQc : IsCompact Q := isCompact_closedBall _ _
  have hQN : Q ⊆ (f '' K')ᶜ ∩ (T ∩ O) :=
    (closedBall_subset_ball (by rw [hεdef]; linarith)).trans hεN
  obtain ⟨δ₁, hδ₁, hδ₁v⟩ := Metric.continuousWithinAt_iff.1 (hv z₀ hz₀D) (ε / 2) (half_pos hε)
  set δ' : ℝ := min δ δ₁ with hδ'def
  have hδ' : 0 < δ' := lt_min hδ hδ₁
  obtain ⟨g, h, Cg, r, hr, hgs, hg, hgi, hgr, hhs, hgh⟩ :=
    exists_halfDisk_coordinate_of_mem_sphere z₀ hz₀ δ' hδ'
  set D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im} with hDdef
  set D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im} with hD₀def
  have hDu : UniqueDiffOn ℝ D := aprD_unique
  have hD₀o : IsOpen D₀ := aprD0_open
  have hD₀D : D₀ ⊆ D := fun z hz => ⟨hz.1, hz.2.le⟩
  have hgD : MapsTo g D (closedBall 0 1 ∩ ball z₀ δ) := fun w hw =>
    ⟨(hg w hw.1 hw.2).2.2.1, by
      rw [mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le (hg w hw.1 hw.2).2.2.2 (min_le_left _ _)⟩
  have hvg : ∀ w ∈ D, dist (v (g w)) (v z₀) < ε / 2 := fun w hw =>
    hδ₁v (hgD hw) (by
      rw [dist_eq_norm]; exact lt_of_lt_of_le (hg w hw.1 hw.2).2.2.2 (min_le_right _ _))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hlim (ε / 2) (half_pos hε))
  have hvQ : MapsTo (fun w => v (g w)) D Q := fun w hw =>
    mem_closedBall.2 ((hvg w hw).le.trans (by linarith))
  have huQ : ∀ k, MapsTo (fun w => u (k + N) (g w)) D Q := fun k w hw => by
    have h1 := hN (k + N) (by omega) _ (hgD hw)
    have h2 := hvg w hw
    have h3 := dist_triangle_left (u (k + N) (g w)) (v z₀) (v (g w))
    exact mem_closedBall.2 (by linarith)
  ---------------------------------------------------------------- maps in the chart
  set W : ℕ → ℂ → E := fun k w => Ψ (u (k + N) (g w)) with hWdef
  set V : ℂ → E := fun w => Ψ (v (g w)) with hVdef
  have hQO' : MapsTo Ψ Q O' := fun x hx =>
    ⟨hΨTS (hQN hx).2.1, by show Φ (Ψ x) ∈ O; rw [hΦΨ x (hQN hx).2.1]; exact (hQN hx).2.2⟩
  have hW1 : ∀ k, ContDiffOn ℝ 1 (W k) D := fun k =>
    (hΨs.of_le h1inf).comp ((hu (k + N)).comp (hgs.of_le h1inf) hgD)
      fun w hw => (hQN (huQ k hw)).2.1
  have hWdiff : ∀ k, ∀ w ∈ D₀, DifferentiableAt ℝ (W k) w := fun k w hw =>
    (((hW1 k).mono hD₀D).differentiableOn one_ne_zero w hw).differentiableAt (hD₀o.mem_nhds hw)
  have hWhol : ∀ k, JHolomorphic.IsJHolomorphicOn (fun p =>
      (fderiv ℝ Φ p).inverse.comp ((Jν (k + N) (Φ p)).comp (fderiv ℝ Φ p))) D₀ (W k) := by
    intro k
    refine (hJν' (k + N)).2.1 D₀ (W k) (fun w hw => hQO' (huQ k (hD₀D hw))) (hWdiff k) ?_
    have h1 : JHolomorphic.IsJHolomorphicOn (Jν (k + N)) D₀ (fun w => u (k + N) (g w)) := by
      refine isJHolomorphicOn_comp_of_differentiableAt (Jν (k + N)) (g '' D₀) D₀ (u (k + N)) ?_ ?_ g
        fun w hw => ⟨(hg w hw.1 hw.2.le).1, mem_image_of_mem _ hw⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact hhol (k + N) (g w) ⟨hgi w hw.1 hw.2, (hgD (hD₀D hw)).2⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact (hJν (k + N)).2.2 _ (hQN (huQ k (hD₀D hw))).2.2
    intro w hw
    have hev : (fun w => Φ (W k w)) =ᶠ[𝓝 w] (fun w => u (k + N) (g w)) :=
      Filter.eventually_of_mem (hD₀o.mem_nhds hw) fun x hx => hΦΨ _ (hQN (huQ k (hD₀D hx))).2.1
    obtain ⟨hd, hdb⟩ := h1 w hw
    refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
    unfold JHolomorphic.dbarJ at hdb ⊢
    show fderiv ℝ (fun w => Φ (W k w)) w 1 +
      Jν (k + N) (Φ (W k w)) (fderiv ℝ (fun w => Φ (W k w)) w Complex.I) = 0
    rw [hev.fderiv_eq, show Φ (W k w) = u (k + N) (g w) from hev.eq_of_nhds]
    exact hdb
  have hWb : ∀ k, ∀ w ∈ D, w.im = 0 → W k w ∈ L := by
    intro k w hw hw0
    obtain ⟨y, hyK, hyv⟩ := hb (k + N) (g w) ⟨hgr w hw.1 hw0, (hgD hw).2⟩
    have hyS : A y ∈ S := by
      by_contra hyS
      exact (hQN (huQ k hw)).1 ⟨y, ⟨hyK, hyS⟩, hyv⟩
    show Ψ (u (k + N) (g w)) ∈ L
    rw [← hyv, ← (hAy y hyS).2.1, hΨΦ _ hyS]
    exact LinearMap.mem_range_self _ _
  have hΨc : ContinuousOn Ψ Q := hΨs.continuousOn.mono fun x hx => (hQN hx).2.1
  have hVc : ContinuousOn V D := hΨc.comp (hv.comp hgs.continuousOn hgD) hvQ
  have hWlim : TendstoLocallyUniformlyOn W V atTop D := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    have huc := hQc.uniformContinuousOn_of_continuous hΨc
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    obtain ⟨d, hd, hdΨ⟩ := Metric.uniformContinuousOn_iff.1 huc e he
    filter_upwards [(tendsto_add_atTop_nat N).eventually
      (Metric.tendstoUniformlyOn_iff.1 hlim d hd)] with k hk w hw
    exact hdΨ _ (hvQ hw) _ (huQ k hw) (hk _ (hgD hw))
  obtain ⟨hVs, hT⟩ := tendstoUniformlyOn_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn
    (fun p => (fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p)))
    (fun k p => (fderiv ℝ Φ p).inverse.comp ((Jν (k + N) (Φ p)).comp (fderiv ℝ Φ p))) O' hJ'
    (fun k => (hJν' (k + N)).1)
    (fun K hK hKc m => by
      have := hconv' K hK hKc m
      rw [Metric.tendstoUniformlyOn_iff] at this ⊢
      exact fun e he => (tendsto_add_atTop_nat N).eventually (this e he)) L hL W V hW1 hWhol hWb hVc
    (fun w hw => hQO' (hvQ hw)) hWlim
  ---------------------------------------------------------------- back to the disk
  set B : Set ℂ := closedBall (0 : ℂ) 1 with hBdef
  have hBu : UniqueDiffOn ℝ B := aprd_unique_closedBall
  have hhB : ∀ z ∈ B ∩ ball z₀ r, h z ∈ D ∧ ‖h z‖ ≤ 1 / 2 ∧ g (h z) = z := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hgh z hz.1 (by rw [← dist_eq_norm]; exact hz.2)
    exact ⟨⟨by linarith, h2⟩, h1, h3⟩
  have hBr : ∀ z ∈ ball z₀ r, ball z₀ r ∈ 𝓝 z := fun z hz => isOpen_ball.mem_nhds hz
  have hrr : ball z₀ r ⊆ ball z₀ (2 * r) := ball_subset_ball (by linarith)
  have hhcd : ∀ z ∈ ball z₀ r, ContDiffAt ℝ ∞ h z := fun z hz =>
    hhs.contDiffAt (isOpen_ball.mem_nhds (hrr hz))
  -- generic formula
  have hback : ∀ (a : ℂ → E) (b : ℂ → E), (∀ w ∈ D, b w = Ψ (a (g w))) →
      (∀ w ∈ D, a (g w) ∈ Q) → ContDiffOn ℝ 1 b D → ∀ z ∈ B ∩ ball z₀ r,
      fderivWithin ℝ a B z = (fderiv ℝ Φ (b (h z))).comp
        ((fderivWithin ℝ b D (h z)).comp (fderiv ℝ h z)) := by
    intro a b hab haQ hbs z hz
    obtain ⟨hhz, -, hghz⟩ := hhB z hz
    have hbS : b (h z) ∈ S := by rw [hab _ hhz]; exact (hQO' (haQ _ hhz)).1
    have h1 : HasFDerivWithinAt h (fderiv ℝ h z) (B ∩ ball z₀ r) z :=
      ((hhcd z hz.2).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have h2 : HasFDerivWithinAt b (fderivWithin ℝ b D (h z)) D (h z) :=
      (hbs.differentiableOn one_ne_zero _ hhz).hasFDerivWithinAt
    have h3 : HasFDerivAt Φ (fderiv ℝ Φ (b (h z))) (b (h z)) :=
      ((hΦs.contDiffAt (hSo.mem_nhds hbS)).differentiableAt (by simp)).hasFDerivAt
    have h4 := h3.comp_hasFDerivWithinAt z (h2.comp z h1 fun x hx => (hhB x hx).1)
    have h5 : HasFDerivWithinAt a ((fderiv ℝ Φ (b (h z))).comp
        ((fderivWithin ℝ b D (h z)).comp (fderiv ℝ h z))) (B ∩ ball z₀ r) z := by
      refine h4.congr (fun x hx => ?_) ?_
      · obtain ⟨hhx, -, hghx⟩ := hhB x hx
        show a x = Φ (b (h x))
        rw [hab _ hhx, hghx, hΦΨ _ (by have := haQ _ hhx; rw [hghx] at this; exact (hQN this).2.1)]
      · show a z = Φ (b (h z))
        rw [hab _ hhz, hghz, hΦΨ _ (by have := haQ _ hhz; rw [hghz] at this; exact (hQN this).2.1)]
    rw [← fderivWithin_inter (hBr z hz.2)]
    exact h5.fderivWithin ((hBu z hz.1).inter (hBr z hz.2))
  have hz₀r : z₀ ∈ B ∩ ball z₀ r := ⟨hz₀B, mem_ball_self hr⟩
  obtain ⟨hh0D, hh0n, hgh0⟩ := hhB z₀ hz₀r
  have hV1 : ContDiffOn ℝ 1 V D := hVs.of_le h1inf
  refine ⟨?_, ?_⟩
  · have hVS : V (h z₀) ∈ S := (hQO' (hvQ hh0D)).1
    have h1 : ContDiffWithinAt ℝ ∞ (fun z => Φ (V (h z))) (B ∩ ball z₀ r) z₀ :=
      (hΦs.contDiffAt (hSo.mem_nhds hVS)).comp_contDiffWithinAt z₀
        ((hVs _ hh0D).comp z₀ (hhcd z₀ hz₀r.2).contDiffWithinAt fun x hx => (hhB x hx).1)
    have h2 : ∀ x ∈ B ∩ ball z₀ r, v x = Φ (V (h x)) := fun x hx => by
      obtain ⟨hhx, -, hghx⟩ := hhB x hx
      show v x = Φ (Ψ (v (g (h x))))
      rw [hΦΨ _ (hQN (hvQ hhx)).2.1]
      show v x = v (g (h x))
      rw [hghx]
    exact (contDiffWithinAt_inter (ball_mem_nhds z₀ hr)).1 (h1.congr h2 (h2 z₀ hz₀r))
  · set Kh : Set ℂ := closedBall (0 : ℂ) (1 / 2) ∩ {z : ℂ | 0 ≤ z.im} with hKhdef
    have hKhc : IsCompact Kh := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
    have hKhD : Kh ⊆ D := fun x hx =>
      ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx.1) (by norm_num), hx.2⟩
    have hhKh : ∀ z ∈ B ∩ ball z₀ r, h z ∈ Kh := fun z hz =>
      ⟨mem_closedBall_zero_iff.2 (hhB z hz).2.1, (hhB z hz).1.2⟩
    -- the filter on indices shifted by `N`
    have hshift : Tendsto (fun q : ℕ × ℂ => (q.1 - N, q.2)) (atTop ×ˢ 𝓝[B] z₀)
        (atTop ×ˢ 𝓝[B] z₀) := (tendsto_sub_atTop_nat N).prodMap tendsto_id
    have hmem : ∀ᶠ z in 𝓝[B] z₀, z ∈ B ∩ ball z₀ r :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hr))
    have hhlim : Tendsto h (𝓝[B] z₀) (𝓝[Kh] (h z₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨((hhcd z₀ hz₀r.2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
        hmem.mono hhKh⟩
    have hprod : Tendsto (fun q : ℕ × ℂ => (q.1, h q.2)) (atTop ×ˢ 𝓝[B] z₀)
        (atTop ×ˢ 𝓝[Kh] (h z₀)) := tendsto_id.prodMap hhlim
    have hWT : Tendsto (fun q : ℕ × ℂ => W q.1 q.2) (atTop ×ˢ 𝓝[Kh] (h z₀)) (𝓝 (V (h z₀))) :=
      aprd_joint W V Kh (h z₀) (hhKh z₀ hz₀r)
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKhc).1 (hWlim.mono hKhD))
        ((hVc _ hh0D).mono hKhD)
    have hDT : Tendsto (fun q : ℕ × ℂ => fderivWithin ℝ (W q.1) D q.2) (atTop ×ˢ 𝓝[Kh] (h z₀))
        (𝓝 (fderivWithin ℝ V D (h z₀))) :=
      aprd_joint (fun k => fderivWithin ℝ (W k) D) (fderivWithin ℝ V D) Kh (h z₀)
        (hhKh z₀ hz₀r) (hT Kh hKhD hKhc)
        ((hV1.continuousOn_fderivWithin hDu le_rfl _ hh0D).mono hKhD)
    have hVS : V (h z₀) ∈ S := (hQO' (hvQ hh0D)).1
    have hdΦ : ContinuousAt (fderiv ℝ Φ) (V (h z₀)) :=
      (hΦs.continuousOn_fderiv_of_isOpen hSo (by simp)).continuousAt (hSo.mem_nhds hVS)
    have hdh : ContinuousAt (fderiv ℝ h) z₀ :=
      (hhs.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
        (isOpen_ball.mem_nhds (hrr hz₀r.2))
    have hfin := aprd_clm_comp (hdΦ.tendsto.comp (hWT.comp hprod)) (aprd_clm_comp (hDT.comp hprod)
      ((hdh.tendsto.mono_left (nhdsWithin_le_nhds (s := B))).comp
        (tendsto_snd (f := (atTop : Filter ℕ)))))
    rw [hback v V (fun _ _ => rfl) (fun w hw => hvQ hw) hV1 z₀ hz₀r]
    refine (hfin.comp hshift).congr' ?_
    filter_upwards [prod_mem_prod (eventually_ge_atTop N) hmem] with q hq
    have hqN : q.1 - N + N = q.1 := Nat.sub_add_cancel hq.1
    have := hback (u (q.1 - N + N)) (W (q.1 - N)) (fun _ _ => rfl) (fun w hw => huQ _ hw) (hW1 _)
      q.2 hq.2
    rw [hqN] at this
    exact this.symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem solution {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (htr : ∀ y ∈ U, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℂ → E) (v : ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (closedBall 0 1 ∩ ball z₀ δ))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) (ball 0 1 ∩ ball z₀ δ) (u ν))
    (hb : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₀ δ, u ν z ∈ f '' K)
    (hv : ContinuousOn v (closedBall 0 1 ∩ ball z₀ δ))
    (hvO : v z₀ ∈ O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1 ∩ ball z₀ δ)) :
    ContDiffWithinAt ℝ ∞ v (closedBall 0 1) z₀ ∧
      Tendsto (fun q : ℕ × ℂ => fderivWithin ℝ (u q.1) (closedBall 0 1) q.2)
        (atTop ×ˢ 𝓝[closedBall 0 1] z₀) (𝓝 (fderivWithin ℝ v (closedBall 0 1) z₀)) :=
  tendsto_fderivWithin_closedBall_of_totallyReal_boundary_aux J Jν O hJ hJν hconv f U hU hf hfinj hfimm htr K hK hKU z₀ hz₀ δ hδ u v hu hhol hb hv hvO hlim
