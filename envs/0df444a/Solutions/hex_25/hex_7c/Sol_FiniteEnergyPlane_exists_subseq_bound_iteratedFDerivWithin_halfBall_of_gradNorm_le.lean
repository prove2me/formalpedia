-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_bound_iteratedFDerivWithin_halfBall_of_gradNorm_le
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T20:57:40.608321+00:00
-- url     : https://prove2.me/submissions/5c74ad5f-dad6-470d-aded-4b43aa5f3d9e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Theorems.hex_0b.hex_29.Thm_FiniteEnergyPlane_norm_iteratedFDerivWithin_comp_add_smul
import Theorems.hex_45.hex_9f.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_add_smul
import Theorems.hex_cd.hex_41.Thm_FiniteEnergyPlane_norm_fderiv_le_mul_gradNorm
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_86.hex_2d.Thm_FiniteEnergyPlane_exists_isCompact_mapsTo_halfPlane_of_gradNorm_le
import Theorems.hex_42.hex_17.Thm_FiniteEnergyPlane_exists_contDiffOn_inverse_of_bijective_fderiv
import Theorems.hex_bc.hex_de.Thm_FiniteEnergyPlane_isAlmostComplexOn_pullback_of_bijective_fderiv
import Theorems.hex_19.hex_6e.Thm_FiniteEnergyPlane_exists_pos_forall_dist_lt_of_injOn
import Theorems.hex_75.hex_74.Thm_FiniteEnergyPlane_norm_sub_le_of_norm_fderiv_le_interior
import Theorems.hex_4c.hex_d0.Thm_FiniteEnergyPlane_continuous_charField
import Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde
import Theorems.hex_69.hex_81.Thm_FiniteEnergyPlane_exists_bounded_iteratedFDerivWithin_halfDisk_of_contDiffOn



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 4000000 in
theorem bpbn_locb (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (x₀ : ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ j in atTop, ∀ z : ℂ, 0 ≤ z.im →
      ‖z - x₀‖ < δ → ‖iteratedFDerivWithin ℝ m (v (ψ j)) {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
  obtain ⟨hJa, -, haC, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have heC : ContDiff ℝ ∞ e := he.1
  have hx₀n : ‖(x₀ : ℂ)‖ = |x₀| := by simp
  ------------------------------------------------------------------
  -- Step 1: images of a fixed half-ball, and a uniform Lipschitz bound
  ------------------------------------------------------------------
  set Q0 : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ closedBall (x₀ : ℂ) 1 with hQ0
  have hHc : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hQ0c : IsCompact Q0 := (isCompact_closedBall _ _).inter_left hHc
  have hS : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ energySurface H := by
    intro k x hx
    obtain ⟨w, hw, hwx⟩ := hb k x hx
    rw [← hwx]
    exact he.2.2.1 (hKρ hw)
  obtain ⟨K', hK'c, hK'0, hev⟩ := exists_isCompact_mapsTo_halfPlane_of_gradNorm_le H hH v R hR
    (fun k => (hv k).of_le (by simp)) hv₀ hS hgrad Q0 Set.inter_subset_left hQ0c
  obtain ⟨A, hA⟩ := hK'c.exists_bound_of_continuousOn (haC.continuousOn.mono hK'0)
  obtain ⟨Mg, hMg⟩ := norm_fderiv_le_mul_gradNorm H hH J hJ A
  set C₁ : ℝ := |Mg| * 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev.and (hR.eventually_gt_atTop (|x₀| + 2)))
  set s1 : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) 1 with hs1
  have hs1c : Convex ℝ s1 := (convex_halfSpace_im_ge 0).inter (convex_ball _ _)
  have hs1i : interior s1 = {z : ℂ | 0 < z.im} ∩ ball (x₀ : ℂ) 1 := by
    rw [hs1, interior_inter, isOpen_ball.interior_eq, Complex.interior_setOfPred_le_im]
  have hs1Q : s1 ⊆ Q0 := Set.inter_subset_inter_right _ ball_subset_closedBall
  have hs1dom : ∀ k ≥ N₀, ∀ z ∈ s1, 0 ≤ z.im ∧ ‖z‖ < R k := by
    intro k hk z hz
    refine ⟨hz.1, ?_⟩
    have h1 : ‖z - x₀‖ < 1 := by simpa [dist_eq_norm] using hz.2
    calc ‖z‖ = ‖(z - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x₀‖ + ‖(x₀ : ℂ)‖ := norm_add_le _ _
      _ < |x₀| + 2 := by rw [hx₀n]; linarith
      _ < R k := (hN₀ k hk).2
  have hgn : ∀ k, ∀ z : ℂ, 0 ≤ gradNorm H (v k) z := fun k z =>
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hDv : ∀ k ≥ N₀, ∀ z ∈ Q0, 0 < z.im → ‖z‖ < R k →
      DifferentiableAt ℝ (v k) z ∧ ‖fderiv ℝ (v k) z‖ ≤ C₁ := by
    intro k hk z hzQ him hlt
    have hdiff : DifferentiableAt ℝ (v k) z := (hhol k z ⟨him, hlt⟩).1
    have hK' : v k z ∈ K' := (hN₀ k hk).1 hzQ
    have h1 := hMg (v k) z hdiff (hK'0 hK') (by simpa using hA _ hK')
    refine ⟨hdiff, h1.trans ?_⟩
    calc Mg * gradNorm H (v k) z ≤ |Mg| * gradNorm H (v k) z :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hgn _ _)
      _ ≤ |Mg| * 2 := mul_le_mul_of_nonneg_left (hgrad k z him hlt) (abs_nonneg _)
  have hLip : ∀ k ≥ N₀, ∀ z ∈ s1, ∀ w ∈ s1, ‖v k z - v k w‖ ≤ C₁ * ‖z - w‖ := by
    intro k hk
    refine norm_sub_le_of_norm_fderiv_le_interior (v k) s1 hs1c ?_ ?_ C₁ ?_
    · refine ⟨(x₀ : ℂ) + Complex.I / 2, ?_⟩
      rw [hs1i]
      refine ⟨by simp, ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_I]
      norm_num
    · exact (hv k).continuousOn.mono fun z hz => hs1dom k hk z hz
    · intro z hz
      rw [hs1i] at hz
      have hz1 : 0 < z.im := hz.1
      have hzs1 : z ∈ s1 := ⟨show (0 : ℝ) ≤ z.im from hz1.le, hz.2⟩
      exact hDv k hk z (hs1Q hzs1) hz1 (hs1dom k hk z hzs1).2
  ------------------------------------------------------------------
  -- Step 2: a subsequence along which v (x₀) converges in e(K)
  ------------------------------------------------------------------
  have hx₀s1 : (x₀ : ℂ) ∈ s1 := ⟨by simp, mem_ball_self one_pos⟩
  have hseq : ∀ j, v (j + N₀) x₀ ∈ e '' K := fun j =>
    hb (j + N₀) x₀ (by linarith [(hN₀ (j + N₀) (by omega)).2, abs_nonneg x₀])
  obtain ⟨ys, hysK, ψ₀, hψ₀, hlim⟩ := (hK.image heC.continuous).tendsto_subseq hseq
  obtain ⟨ws, hwsK, rfl⟩ := hysK
  set ψ : ℕ → ℕ := fun j => ψ₀ j + N₀ with hψ_def
  have hψ : StrictMono ψ := fun a b hab => by simp only [hψ_def]; have := hψ₀ hab; omega
  have hψN : ∀ j, N₀ ≤ ψ j := fun j => by simp [hψ_def]
  have hlim' : Tendsto (fun j => v (ψ j) x₀) atTop (𝓝 (e ws)) := hlim
  have hews0 : e ws ≠ 0 := by
    have hmem : ∀ j, v (ψ j) x₀ ∈ K' := fun j =>
      (hN₀ (ψ j) (hψN j)).1 (hs1Q hx₀s1)
    exact hK'0 (hK'c.isClosed.mem_of_tendsto hlim' (Eventually.of_forall hmem))
  ------------------------------------------------------------------
  -- Step 3: the chart Ψ (p) = e (ws + p.1) + Nmap p.2
  ------------------------------------------------------------------
  have hwsρ : ws ∈ ball (0 : ℂ) ρ := hKρ hwsK
  set A0 : ℂ →L[ℝ] V 1 := fderiv ℝ e ws with hA0
  set Nmap : ℂ →L[ℝ] V 1 := (Jtilde H J (e ws)).comp A0 with hNmap
  set Ψ : ℂ × ℂ → V 1 := fun p => e (ws + p.1) + Nmap p.2 with hΨ_def
  have hΨ : ContDiff ℝ ∞ Ψ :=
    (heC.comp (contDiff_const.add contDiff_fst)).add (Nmap.contDiff.comp contDiff_snd)
  have hΨd : ∀ p : ℂ × ℂ, HasFDerivAt Ψ ((fderiv ℝ e (ws + p.1)).comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ) + Nmap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p := by
    intro p
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => ws + p.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) p :=
      (hasFDerivAt_fst).const_add ws
    have h2 := ((heC.differentiable (by simp)) (ws + p.1)).hasFDerivAt.comp p h1
    exact h2.add (Nmap.hasFDerivAt.comp p hasFDerivAt_snd)
  have hΨ0 : Ψ 0 = e ws := by simp [hΨ_def]
  have hΨa : ∀ a : ℂ, Ψ (a, 0) = e (ws + a) := by intro a; simp [hΨ_def]
  have hTR := isCompl_range_fderiv_map_jtilde H hH J hJ e ρ he
  have hJsq : ∀ y : V 1, y ≠ 0 → ∀ x, Jtilde H J y (Jtilde H J y x) = -x := by
    intro y hy x
    have := congrArg (fun T : V 1 →L[ℝ] V 1 => T x) (hJa.2.2 y hy)
    simpa using this
  have hbij0 : Function.Bijective (fderiv ℝ Ψ 0) := by
    rw [(hΨd 0).fderiv]
    have hinj : Function.Injective ((fderiv ℝ e (ws + (0 : ℂ × ℂ).1)).comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ) + Nmap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      simp only [Prod.fst_zero, add_zero, ContinuousLinearMap.coe_add, ContinuousLinearMap.coe_comp,
        LinearMap.add_apply, LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hNmap] at hab
      have hdisj := (hTR ws hwsρ (hK₀ ws hwsK)).disjoint
      have hmem1 : A0 a ∈ LinearMap.range (A0 : ℂ →ₗ[ℝ] V 1) := ⟨a, rfl⟩
      have hmem2 : A0 a ∈ (LinearMap.range (A0 : ℂ →ₗ[ℝ] V 1)).map
          (Jtilde H J (e ws) : V 1 →ₗ[ℝ] V 1) := by
        have : A0 a = Jtilde H J (e ws) (A0 (-b)) := by
          rw [map_neg, map_neg]; exact eq_neg_of_add_eq_zero_left hab
        rw [this]
        exact ⟨A0 (-b), ⟨-b, rfl⟩, rfl⟩
      have ha0 : A0 a = 0 := (Submodule.disjoint_def.1 hdisj) _ hmem1 hmem2
      have hinjA : Function.Injective A0 := he.2.2.2.2 ws hwsρ
      have ha : a = 0 := hinjA (ha0.trans (map_zero A0).symm)
      have hab' : Jtilde H J (e ws) (A0 b) = 0 := by
        have h : A0 a + Jtilde H J (e ws) (A0 b) = 0 := hab
        rw [ha0, zero_add] at h; exact h
      have hb0 : A0 b = 0 := by
        have := congrArg (Jtilde H J (e ws)) hab'
        rw [hJsq _ hews0, map_zero] at this
        exact neg_eq_zero.1 this
      have hb' : b = 0 := hinjA (hb0.trans (map_zero A0).symm)
      rw [ha, hb']; rfl
    refine ⟨hinj, ?_⟩
    have hfr : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
      rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_fin_fun]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
  -- parameters near ws where total reality holds
  obtain ⟨ε₀, hε₀, hε₀b⟩ : ∃ ε₀ > 0, ∀ a : ℂ, ‖a‖ < ε₀ →
      ws + a ∈ ball (0 : ℂ) ρ ∧ charField e (ws + a) ≠ 0 := by
    have hop : IsOpen (ball (0 : ℂ) ρ ∩ {z | charField e z ≠ 0}) :=
      isOpen_ball.inter (isOpen_ne_fun (continuous_charField e (heC.of_le (by simp))) continuous_const)
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hop ws ⟨hwsρ, hK₀ ws hwsK⟩
    refine ⟨ε, hε, fun a ha => hsub ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact ha
  set G : Set (ℂ × ℂ) := {p | ‖p.1‖ < ε₀ ∧ Ψ p ≠ 0} with hG
  have hGn : G ∈ 𝓝 (0 : ℂ × ℂ) := by
    refine IsOpen.mem_nhds ?_ ?_
    · exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_ne_fun hΨ.continuous continuous_const)
    · exact ⟨by simpa using hε₀, by rw [hΨ0]; exact hews0⟩
  obtain ⟨O, W, Φ, hOo, h0O, hOG, hWo, hΨOW, hΦWO, hΦΨ, hΨΦ, hΦsm, hbijO⟩ :=
    exists_contDiffOn_inverse_of_bijective_fderiv Ψ hΨ 0 hbij0 G hGn
  obtain ⟨hJ'a, hJ'hol, hJ'TR⟩ := isAlmostComplexOn_pullback_of_bijective_fderiv (Jtilde H J)
    {y : V 1 | y ≠ 0} hJa Ψ O hOo hΨ.contDiffOn (fun p hp => (hOG hp).2) hbijO
  set J' : ℂ × ℂ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    fun p => (fderiv ℝ Ψ p).inverse.comp ((Jtilde H J (Ψ p)).comp (fderiv ℝ Ψ p)) with hJ'
  set L : Submodule ℝ (ℂ × ℂ) := LinearMap.range (LinearMap.inl ℝ ℂ ℂ) with hL
  have hLtr : ∀ p ∈ O, p ∈ L → IsCompl L (L.map (J' p : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ))) := by
    intro p hp hpL
    obtain ⟨a, rfl⟩ := hpL
    have hpa : (LinearMap.inl ℝ ℂ ℂ a) = (a, 0) := rfl
    rw [hpa] at hp ⊢
    have ha := hε₀b a (by simpa using (hOG hp).1)
    refine hJ'TR (a, 0) hp L ?_
    have hmap : L.map (fderiv ℝ Ψ (a, 0) : (ℂ × ℂ) →ₗ[ℝ] V 1) =
        LinearMap.range (fderiv ℝ e (ws + a) : ℂ →ₗ[ℝ] V 1) := by
      rw [(hΨd (a, 0)).fderiv]
      ext y
      simp only [hL, Submodule.mem_map, LinearMap.mem_range, LinearMap.coe_inl]
      constructor
      · rintro ⟨q, ⟨c, rfl⟩, rfl⟩
        exact ⟨c, by simp⟩
      · rintro ⟨c, rfl⟩
        exact ⟨(c, 0), ⟨c, rfl⟩, by simp⟩
    rw [hmap, hΨa]
    exact hTR (ws + a) ha.1 ha.2
  ------------------------------------------------------------------
  -- Step 4: radii
  ------------------------------------------------------------------
  obtain ⟨r₀, hr₀, hr₀O⟩ : ∃ r₀ > 0, closedBall (0 : ℂ × ℂ) r₀ ⊆ O := by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hOo 0 h0O
    exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  have hΦ0 : Φ (e ws) = 0 := by rw [← hΨ0]; exact hΦΨ 0 h0O
  have hewsW : e ws ∈ W := by rw [← hΨ0]; exact hΨOW h0O
  obtain ⟨η₁, hη₁, hη₁W⟩ : ∃ η > 0, closedBall (e ws) η ⊆ W := by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hWo _ hewsW
    exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  obtain ⟨η₂, hη₂, hη₂Φ⟩ : ∃ η > 0, ∀ y, dist y (e ws) < η → ‖Φ y‖ < r₀ := by
    have hc : ContinuousAt Φ (e ws) := hΦsm.continuousOn.continuousAt (hWo.mem_nhds hewsW)
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hc r₀ hr₀
    exact ⟨η, hη, fun y hy => by simpa [hΦ0, dist_eq_norm] using h hy⟩
  obtain ⟨η₃, hη₃, hη₃inj⟩ := exists_pos_forall_dist_lt_of_injOn e K hK heC.continuous.continuousOn
    (he.2.2.2.1.mono hKρ) ws hwsK r₀ hr₀
  set η : ℝ := min η₁ (min η₂ η₃) with hη
  have hηpos : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  have hηW : closedBall (e ws) η ⊆ W := (closedBall_subset_closedBall (min_le_left _ _)).trans hη₁W
  obtain ⟨CΦ, hCΦ⟩ := (isCompact_closedBall (e ws) η).exists_bound_of_continuousOn
    ((hΦsm.continuousOn_fderiv_of_isOpen hWo (by simp)).mono hηW)
  have hCΦ0 : 0 ≤ CΦ := (norm_nonneg _).trans (hCΦ _ (mem_closedBall_self hηpos.le))
  set δ : ℝ := min (1 / 2) (η / (2 * (C₁ + 1))) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδle : δ ≤ 1 / 2 := min_le_left _ _
  have hC₁δ : C₁ * δ < η / 2 := by
    have h1 : δ ≤ η / (2 * (C₁ + 1)) := min_le_right _ _
    have h2 : C₁ * δ ≤ C₁ * (η / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left h1 hC₁0
    have h3 : C₁ * (η / (2 * (C₁ + 1))) < η / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hlim') (η / 2) (by positivity))
  ------------------------------------------------------------------
  -- Step 5: the rescaled maps in the chart
  ------------------------------------------------------------------
  set D : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} with hD
  set D₀ : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} with hD₀
  set aff : ℂ → ℂ := fun ζ => (x₀ : ℂ) + δ • ζ with haff
  have haffC : ContDiff ℝ ∞ aff := by fun_prop
  set u : ℕ → ℂ → ℂ × ℂ := fun ν ζ => Φ (v (ψ (ν + j₀)) (aff ζ)) with hu
  have hkN : ∀ ν, N₀ ≤ ψ (ν + j₀) := fun ν => hψN _
  -- facts at points of the half-disc
  have hpt : ∀ ν, ∀ ζ ∈ D, aff ζ ∈ s1 ∧ ‖aff ζ - x₀‖ < δ ∧
      v (ψ (ν + j₀)) (aff ζ) ∈ ball (e ws) η := by
    intro ν ζ hζ
    have hn : ‖aff ζ - x₀‖ < δ := by
      simp only [haff, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
      nlinarith [hζ.1, norm_nonneg ζ]
    have hs : aff ζ ∈ s1 := by
      refine ⟨?_, ?_⟩
      · simp only [haff, Set.mem_setOf_eq, Complex.add_im, Complex.ofReal_im, zero_add,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re]
        simp only [Complex.ofReal_im, zero_mul, add_zero]
        exact mul_nonneg hδpos.le hζ.2
      · rw [mem_ball, dist_eq_norm]; linarith
    refine ⟨hs, hn, ?_⟩
    have hk := hkN ν
    have h1 := hLip _ hk _ hs _ hx₀s1
    have h2 : dist (v (ψ (ν + j₀)) x₀) (e ws) < η / 2 := hj₀ (ν + j₀) (by omega)
    rw [mem_ball, dist_eq_norm]
    rw [dist_eq_norm] at h2
    calc ‖v (ψ (ν + j₀)) (aff ζ) - e ws‖
        ≤ ‖v (ψ (ν + j₀)) (aff ζ) - v (ψ (ν + j₀)) x₀‖ + ‖v (ψ (ν + j₀)) x₀ - e ws‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < C₁ * δ + η / 2 := by
          have : C₁ * ‖aff ζ - x₀‖ ≤ C₁ * δ := mul_le_mul_of_nonneg_left hn.le hC₁0
          linarith
      _ < η := by linarith
  have hW : ∀ ν, ∀ ζ ∈ D, v (ψ (ν + j₀)) (aff ζ) ∈ W := fun ν ζ hζ =>
    hηW (ball_subset_closedBall (hpt ν ζ hζ).2.2)
  have hmapsK : ∀ ν, Set.MapsTo (u ν) D (closedBall 0 r₀) := by
    intro ν ζ hζ
    rw [mem_closedBall_zero_iff]
    refine (hη₂Φ _ ?_).le
    exact lt_of_lt_of_le (hpt ν ζ hζ).2.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hdom : ∀ ν, Set.MapsTo aff D {z | 0 ≤ z.im ∧ ‖z‖ < R (ψ (ν + j₀))} := fun ν ζ hζ =>
    hs1dom _ (hkN ν) _ (hpt ν ζ hζ).1
  have hsm : ∀ ν, ContDiffOn ℝ ∞ (u ν) D := fun ν =>
    hΦsm.comp ((hv _).comp haffC.contDiffOn (hdom ν)) (fun ζ hζ => hW ν ζ hζ)
  have hD₀o : IsOpen D₀ := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hD₀D : D₀ ⊆ D := fun ζ hζ => ⟨hζ.1, hζ.2.le⟩
  have hdiffu : ∀ ν, ∀ ζ ∈ D₀, DifferentiableAt ℝ (u ν) ζ := fun ν ζ hζ =>
    ((hsm ν).differentiableOn (by simp) ζ (hD₀D hζ)).differentiableAt
      (Filter.mem_of_superset (hD₀o.mem_nhds hζ) hD₀D)
  have hholaff : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jtilde H J) D₀
      (fun ζ => v (ψ (ν + j₀)) (aff ζ)) := by
    intro ν ζ hζ
    have hdz := hdom ν (hD₀D hζ)
    have him : 0 < (aff ζ).im := by
      simp only [haff, Complex.add_im, Complex.ofReal_im, zero_add, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]
      exact mul_pos hδpos hζ.2
    exact (isJHolomorphicOn_comp_add_smul (Jtilde H J) _ (v (ψ (ν + j₀))) (hhol _) (x₀ : ℂ) δ).1 ζ
      ⟨him, hdz.2⟩
  have hholu : ∀ ν, JHolomorphic.IsJHolomorphicOn J' D₀ (u ν) := by
    intro ν
    refine hJ'hol D₀ (u ν) (fun ζ hζ => hr₀O (hmapsK ν (hD₀D hζ))) (hdiffu ν) ?_
    intro ζ hζ
    have heq : (fun ζ => Ψ (u ν ζ)) =ᶠ[𝓝 ζ] fun ζ => v (ψ (ν + j₀)) (aff ζ) := by
      filter_upwards [hD₀o.mem_nhds hζ] with ξ hξ
      exact hΨΦ _ (hW ν ξ (hD₀D hξ))
    obtain ⟨h1, h2⟩ := hholaff ν ζ hζ
    refine ⟨heq.differentiableAt_iff.2 h1, ?_⟩
    have e1 : fderiv ℝ (fun ζ => Ψ (u ν ζ)) ζ =
        fderiv ℝ (fun ζ => v (ψ (ν + j₀)) (aff ζ)) ζ := heq.fderiv_eq
    have e2 : Ψ (u ν ζ) = v (ψ (ν + j₀)) (aff ζ) := heq.eq_of_nhds
    show fderiv ℝ (fun ζ => Ψ (u ν ζ)) ζ 1 +
      Jtilde H J (Ψ (u ν ζ)) (fderiv ℝ (fun ζ => Ψ (u ν ζ)) ζ Complex.I) = 0
    rw [e1, e2]
    exact h2
  have hbdry : ∀ ν, ∀ ζ ∈ D, ζ.im = 0 → u ν ζ ∈ L := by
    intro ν ζ hζ him
    have hreal : aff ζ = ((x₀ + δ * ζ.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [haff, him]
    obtain ⟨hs, -, hball⟩ := hpt ν ζ hζ
    have hdz := hs1dom _ (hkN ν) _ hs
    have habs : |x₀ + δ * ζ.re| < R (ψ (ν + j₀)) := by
      have := hdz.2
      rw [hreal, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
    obtain ⟨w, hwK, hwv⟩ := hb _ _ habs
    rw [← hreal] at hwv
    have hdw : dist w ws < r₀ := by
      refine hη₃inj w hwK ?_
      rw [hwv]
      exact lt_of_lt_of_le hball ((min_le_right _ _).trans (min_le_right _ _))
    have hO : (w - ws, (0 : ℂ)) ∈ O := by
      apply hr₀O
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      simp only [norm_zero]
      rw [max_eq_left (norm_nonneg _), ← dist_eq_norm]
      exact hdw.le
    have hΨw : Ψ (w - ws, 0) = e w := by rw [hΨa, add_sub_cancel]
    show Φ (v (ψ (ν + j₀)) (aff ζ)) ∈ L
    rw [← hwv, ← hΨw, hΦΨ _ hO]
    exact ⟨w - ws, rfl⟩
  have hderb : ∃ C : ℝ, ∀ ν, ∀ ζ ∈ D₀, ‖fderiv ℝ (u ν) ζ‖ ≤ C := by
    refine ⟨CΦ * (δ * C₁), fun ν ζ hζ => ?_⟩
    obtain ⟨hs, -, hball⟩ := hpt ν ζ (hD₀D hζ)
    have him : 0 < (aff ζ).im := by
      simp only [haff, Complex.add_im, Complex.ofReal_im, zero_add, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]
      exact mul_pos hδpos hζ.2
    have hdz := hs1dom _ (hkN ν) _ hs
    obtain ⟨hdiffv, hboundv⟩ := hDv _ (hkN ν) _ (hs1Q hs) him hdz.2
    have hW' := hW ν ζ (hD₀D hζ)
    have hΦd : DifferentiableAt ℝ Φ (v (ψ (ν + j₀)) (aff ζ)) :=
      (hΦsm.differentiableOn (by simp) _ hW').differentiableAt (hWo.mem_nhds hW')
    have hgd : DifferentiableAt ℝ (fun ζ => v (ψ (ν + j₀)) (aff ζ)) ζ :=
      (hholaff ν ζ hζ).1
    have hfd := (isJHolomorphicOn_comp_add_smul (Jtilde H J) _ (v (ψ (ν + j₀))) (hhol _)
      (x₀ : ℂ) δ).2 ζ ⟨him, hdz.2⟩
    have hcomp : fderiv ℝ (u ν) ζ = (fderiv ℝ Φ (v (ψ (ν + j₀)) (aff ζ))).comp
        (fderiv ℝ (fun ζ => v (ψ (ν + j₀)) (aff ζ)) ζ) :=
      fderiv_comp (g := Φ) (f := fun ζ => v (ψ (ν + j₀)) (aff ζ)) ζ hΦd hgd
    rw [hcomp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hCΦ _ (ball_subset_closedBall hball)) ?_ (norm_nonneg _) hCΦ0
    change ‖fderiv ℝ (fun w => v (ψ (ν + j₀)) ((x₀ : ℂ) + δ • w)) ζ‖ ≤ δ * C₁
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    exact mul_le_mul_of_nonneg_left hboundv hδpos.le
  have hconst : JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => J') J' O := fun K _ _ m =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε
  obtain ⟨N₁, hN₁⟩ := exists_bounded_iteratedFDerivWithin_halfDisk_of_contDiffOn J' (fun _ => J') O
    (closedBall 0 r₀) hJ'a (fun _ => hJ'a) hconst L hLtr (isCompact_closedBall _ _) hr₀O u 0
    (fun ν => (hsm ν).of_le (by simp)) hholu hmapsK hbdry hderb (fun ν _ => hsm ν)
  ------------------------------------------------------------------
  -- Step 6: pulling the bounds back
  ------------------------------------------------------------------
  have hDconv : Convex ℝ D := by
    have : D = ball (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := by
      ext z; simp [hD, mem_ball_zero_iff]
    rw [this]
    exact (convex_ball _ _).inter (convex_halfSpace_im_ge 0)
  have hDint : (interior D).Nonempty := by
    refine ⟨Complex.I / 2, mem_interior_iff_mem_nhds.2 ?_⟩
    refine Filter.mem_of_superset (hD₀o.mem_nhds ?_) hD₀D
    refine ⟨?_, ?_⟩
    · rw [norm_div, Complex.norm_I]; norm_num
    · simp
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_convex hDconv hDint
  refine ⟨ψ, hψ, δ / 2, by positivity, fun m => ?_⟩
  have hMi : ∀ i : ℕ, ∃ M : ℝ, ∀ ν ≥ N₁, ∀ z ∈ D, ‖z‖ ≤ 1 / 2 →
      ‖iteratedFDerivWithin ℝ i (u ν) D z‖ ≤ M := fun i => hN₁ (1 / 2) (by norm_num) i
  choose Mf hMf using hMi
  set Mx : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), |Mf i| with hMx
  have hMx1 : 1 ≤ Mx := by
    have : 0 ≤ ∑ i ∈ Finset.range (m + 1), |Mf i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hMfx : ∀ i ≤ m, Mf i ≤ Mx := by
    intro i hi
    have h1 : |Mf i| ≤ ∑ i ∈ Finset.range (m + 1), |Mf i| :=
      Finset.single_le_sum (f := fun i => |Mf i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    linarith [le_abs_self (Mf i)]
  have hCΨi : ∀ i : ℕ, ∃ C : ℝ, ∀ p ∈ closedBall (0 : ℂ × ℂ) r₀, ‖iteratedFDeriv ℝ i Ψ p‖ ≤ C :=
    fun i => (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hΨ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn
  choose CΨf hCΨf using hCΨi
  set CΨ : ℝ := ∑ i ∈ Finset.range (m + 1), |CΨf i| with hCΨ
  set Dc : ℝ := |δ⁻¹| * Mx with hDc
  refine ⟨(m.factorial : ℝ) * CΨ * Dc ^ m, ?_⟩
  filter_upwards [eventually_ge_atTop (N₁ + j₀)] with j hj z hz0 hzx
  obtain ⟨ν, rfl⟩ : ∃ ν, j = ν + j₀ := ⟨j - j₀, by omega⟩
  have hνN : N₁ ≤ ν := by omega
  set c' : ℂ := -(δ⁻¹ • (x₀ : ℂ)) with hc'
  set f : ℂ → ℂ × ℂ := fun z => u ν (c' + δ⁻¹ • z) with hf
  have hlin : ∀ z : ℂ, c' + δ⁻¹ • z = δ⁻¹ • (z - x₀) := by
    intro z; rw [hc', smul_sub]; abel
  have hback : ∀ z : ℂ, aff (c' + δ⁻¹ • z) = z := by
    intro z
    simp only [haff]
    rw [hlin, smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
  set S : Set ℂ := {z | c' + δ⁻¹ • z ∈ D} with hSdef
  have hSeq : S = {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) δ := by
    ext z
    simp only [hSdef, hD, Set.mem_setOf_eq, Set.mem_inter_iff, mem_ball, dist_eq_norm, hlin,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδpos]
    have hi : (δ⁻¹ • (z - (x₀ : ℂ))).im = δ⁻¹ * z.im := by
      simp [Complex.real_smul]
    rw [hi, inv_mul_lt_iff₀ hδpos, mul_one]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mul_nonneg_iff_of_pos_left (inv_pos.2 hδpos)).1 h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, mul_nonneg (inv_pos.2 hδpos).le h1⟩
  have hzball : z ∈ ball (x₀ : ℂ) δ := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hzS : z ∈ S := by rw [hSeq]; exact ⟨hz0, hzball⟩
  have hSu : UniqueDiffOn ℝ S := by
    rw [hSeq]
    refine uniqueDiffOn_convex ((convex_halfSpace_im_ge 0).inter (convex_ball _ _)) ?_
    refine ⟨(x₀ : ℂ) + Complex.I * (δ / 2 : ℝ), ?_⟩
    rw [interior_inter, isOpen_ball.interior_eq, Complex.interior_setOfPred_le_im]
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_setOf_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
      positivity
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
  have hfz : c' + δ⁻¹ • z ∈ D := hzS
  have hfsmall : ‖c' + δ⁻¹ • z‖ ≤ 1 / 2 := by
    rw [hlin, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδpos, inv_mul_le_iff₀ hδpos]
    linarith
  have heqS : Set.EqOn (v (ψ (ν + j₀))) (Ψ ∘ f) S := by
    intro y hy
    simp only [Function.comp_apply, hf, hu]
    rw [hback, hΨΦ _ (by have := hW ν _ hy; rwa [hback] at this)]
  have hfsm : ContDiffOn ℝ ∞ f S :=
    (hsm ν).comp (by fun_prop : ContDiff ℝ ∞ fun z : ℂ => c' + δ⁻¹ • z).contDiffOn
      (fun y hy => hy)
  rw [← iteratedFDerivWithin_inter_open isOpen_ball hzball, ← hSeq,
    iteratedFDerivWithin_congr heqS hzS]
  refine norm_iteratedFDerivWithin_comp_le hΨ.contDiffOn hfsm (WithTop.coe_le_coe.mpr le_top)
    uniqueDiffOn_univ hSu (Set.mapsTo_univ _ _) hzS ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_univ]
    have h1 := hCΨf i (f z) (hmapsK ν hfz)
    have h2 : |CΨf i| ≤ CΨ :=
      Finset.single_le_sum (f := fun i => |CΨf i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    linarith [le_abs_self (CΨf i)]
  · intro i hi1 hi
    rw [hf, hSdef, norm_iteratedFDerivWithin_comp_add_smul (u ν) D hDu c' δ⁻¹
      (inv_ne_zero hδpos.ne') i z hfz]
    have h1 := hMf i ν hνN _ hfz hfsmall
    have h2 : Mf i ≤ Mx ^ i := (hMfx i hi).trans (le_self_pow₀ hMx1 (by omega))
    rw [hDc, mul_pow]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg (abs_nonneg _) _)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (x₀ : ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ j in atTop, ∀ z : ℂ, 0 ≤ z.im →
      ‖z - x₀‖ < δ → ‖iteratedFDerivWithin ℝ m (v (ψ j)) {z : ℂ | 0 ≤ z.im} z‖ ≤ M :=
  bpbn_locb H hH J hJ e ρ he K hK hKρ hK₀ v R hR hv hv₀ hhol hb hgrad x₀
