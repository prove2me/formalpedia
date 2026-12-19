-- Prove2me | solution 1 for FiniteEnergyPlane.exists_weighted_third_deriv_bound_of_close_puncturedDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T16:35:50.689322+00:00
-- url     : https://prove2.me/submissions/4cd511da-4aba-4065-ad7b-218ac2996d69

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Mathlib
import Theorems.hex_ee.hex_34.Thm_FiniteEnergyPlane_exists_norm_sub_le_of_symplCoord_close
import Theorems.hex_17.hex_29.Thm_FiniteEnergyPlane_exists_weight_mul_norm_fderiv_symplCoord_le
import Theorems.hex_09.hex_52.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_jtilde_family
import Theorems.hex_39.hex_54.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_jtilde_family_near_sphere
import Theorems.hex_d8.hex_49.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_comp
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_dc.hex_a5.Thm_FiniteEnergyPlane_jtilde_smul_of_pos



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem secS_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 < f i) :
    ∃ ε > 0, ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ε (f a), lt_min hε (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs i hi)

/-- uniform separation of the punctures -/
theorem secS_geom (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ D > 0, D ≤ 1 / 4 ∧ (∀ w ∈ Γ₀, ∀ x, ‖x - w‖ ≤ 4 * D → ‖x‖ < 1) ∧
      ∀ w ∈ Γ₀, ∀ w' ∈ Γ₀, w ≠ w' → 8 * D ≤ dist w w' := by
  classical
  obtain ⟨a, ha, h1⟩ := secS_pos Γ₀ (fun w => 1 - ‖w‖) fun w hw => by
    have := mem_ball_zero_iff.1 (hΓ₀ hw); linarith
  obtain ⟨b, hb, h2⟩ := secS_pos Γ₀.offDiag (fun p => dist p.1 p.2) fun p hp =>
    dist_pos.2 (Finset.mem_offDiag.1 hp).2.2
  refine ⟨min (1 / 4) (min (a / 8) (b / 8)), by positivity, min_le_left _ _, fun w hw x hx => ?_,
    fun w hw w' hw' hne => ?_⟩
  · have h3 : min (1 / 4) (min (a / 8) (b / 8)) ≤ a / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 := h1 w hw
    have h5 : ‖x‖ ≤ ‖x - w‖ + ‖w‖ := by simpa using norm_add_le (x - w) w
    linarith
  · have h3 : min (1 / 4) (min (a / 8) (b / 8)) ≤ b / 8 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h4 := h2 (w, w') (Finset.mem_offDiag.2 ⟨hw, hw', hne⟩)
    simp only at h4; linarith

theorem secS_contDiffAt (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {y : V 1} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (symplCoord H) y :=
  (contDiffAt_aCoord_proj H hH y hy).1.prodMk (contDiffAt_aCoord_proj H hH y hy).2

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem secG_scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a : E) {l : ℝ} (hl : 0 < l) (k : ℕ)
    (q : E) : ‖iteratedFDeriv ℝ k (fun q => f (a + l • q)) q‖ =
      l ^ k * ‖iteratedFDeriv ℝ k f (a + l • q)‖ := by
  let g : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 l hl.ne')
  have hg : ∀ x, g x = l • x := fun x => rfl
  have h1 : iteratedFDeriv ℝ k (fun q => f (a + l • q)) q =
      l ^ k • iteratedFDeriv ℝ k f (a + l • q) := by
    have h0 := g.iteratedFDerivWithin_comp_right (fun y => f (a + y)) uniqueDiffOn_univ
      (mem_univ (g q)) k
    rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
      iteratedFDeriv_comp_add_left] at h0
    have h2 : (fun q => f (a + l • q)) = (fun y => f (a + y)) ∘ g := by ext x; simp [hg]
    rw [h2, h0]
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.smul_apply, hg]
    have h3 := (iteratedFDeriv ℝ k f (a + l • q)).map_smul_univ (fun _ => l) v
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
    exact h3
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hl k)]

theorem secG_upper {Γ₀ : Finset ℂ} (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {w : ℂ} (hw : w ∈ Γ₀) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) : cylWeight Γ₀ x ≤ 2 ^ Γ₀.card * ‖x - w‖ := by
  classical
  unfold cylWeight
  rw [← Finset.mul_prod_erase Γ₀ _ hw, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ∏ v ∈ Γ₀.erase w, ‖x - v‖ ≤ ∏ _v ∈ Γ₀.erase w, (2 : ℝ) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun v hv => by
      have h2 := mem_ball_zero_iff.1 (hΓ₀ (Finset.mem_of_mem_erase hv))
      have h3 := mem_ball_zero_iff.1 hx
      exact (norm_sub_le _ _).trans (by linarith)
  rw [Finset.prod_const] at h1
  exact h1.trans (pow_le_pow_right₀ one_le_two (Finset.card_erase_le))

theorem secG_upper' {Γ₀ : Finset ℂ} (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) : cylWeight Γ₀ x ≤ 2 ^ Γ₀.card := by
  unfold cylWeight
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun v hv => ?_
  have h2 := mem_ball_zero_iff.1 (hΓ₀ hv)
  have h3 := mem_ball_zero_iff.1 hx
  exact (norm_sub_le _ _).trans (by linarith)

theorem secG_compare {Γ₀ : Finset ℂ} {x y : ℂ} (h : ∀ v ∈ Γ₀, ‖x - v‖ ≤ 2 * ‖y - v‖) :
    cylWeight Γ₀ x ≤ 2 ^ Γ₀.card * cylWeight Γ₀ y := by
  unfold cylWeight
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) h

/-- derivatives of the identity -/
theorem secG_id (i : ℕ) (hi : 1 ≤ i) (z : ℂ) : ‖iteratedFDeriv ℝ i (fun x : ℂ => x) z‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have h1 : fderiv ℝ (fun x : ℂ => x) = fun _ => ContinuousLinearMap.id ℝ ℂ := by
    funext x; exact fderiv_id'
  rw [h1]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne hj.ne']; simp

/-- one rescaled estimate at an interior point -/
theorem secG_interior (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ Γ : Finset ℂ) (u₀ u : ℂ → V 1) (ψ : ℂ → ℂ) (κ B : ℝ)
    (hκ : κ ≤ 1 / 2)
    (hs : ContDiffOn ℝ ∞ u (ball 0 1 \ Γ))
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ) u)
    (hne : ∀ y ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), u y ≠ 0)
    (hψs : ContDiff ℝ ∞ ψ) (hψb : Function.Bijective ψ)
    (hψm : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ψ x ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ))
    (hψ3 : ∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ)
    (z : ℂ) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hN : 0 < ‖u₀ z‖)
    (hball : ∀ q, ‖q - z‖ < 2 * s → q ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      ‖u₀ q - u₀ z‖ ≤ 1 / 2 * ‖u₀ z‖ ∧ ‖u (ψ q) - u₀ q‖ ≤ 1 / 2 * ‖u₀ q‖ ∧
      2 * s * ‖fderiv ℝ (fun x => u (ψ x)) q‖ ≤ B * ‖u₀ z‖) :
    ∃ (v : ℂ → V 1) (φ : ℂ → ℂ), (ContDiffOn ℝ ∞ v (ball (0 : ℂ) 1) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v ∧
      MapsTo v (ball 0 1) (closedBall (0 : V 1) 3 \ ball 0 (1 / 8)) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ‖fderiv ℝ v ζ‖ ≤ B) ∧
      ContDiff ℝ ∞ φ ∧ φ 0 = (0 : ℂ) ∧ (∀ i ≤ 3, ‖iteratedFDeriv ℝ i φ 0‖ ≤ 2) ∧
      ∀ k : ℕ, s ^ k * ‖iteratedFDeriv ℝ k (fun x => u (ψ x)) z‖ =
        ‖u₀ z‖ * ‖iteratedFDeriv ℝ k (fun ζ => v (φ ζ)) 0‖ := by
  set N := ‖u₀ z‖ with hNd
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) := isOpen_ball.sdiff Γ.finite_toSet.isClosed
  have hψd : ∀ x, ‖fderiv ℝ ψ x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := fun x => by
    have h1 := (hψ3 1 (by norm_num) x).trans hκ
    rw [norm_iteratedFDeriv_one] at h1
    have h2 : fderiv ℝ (fun x => ψ x - x) x = fderiv ℝ ψ x - ContinuousLinearMap.id ℝ ℂ :=
      (((hψs.differentiable (by simp)) x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
    rwa [h2] at h1
  -- the points `ψ z + s ζ`
  have hpt : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ q, ψ q = ψ z + s • ζ ∧ ‖q - z‖ < 2 * s := by
    intro ζ hζ
    obtain ⟨q, hq⟩ := hψb.2 (ψ z + s • ζ)
    refine ⟨q, hq, ?_⟩
    have h1 : ‖(ψ q - q) - (ψ z - z)‖ ≤ 1 / 2 * ‖q - z‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => ψ x - x)
        (fun x _ => ((hψs.differentiable (by simp)) x).sub differentiableAt_id)
        (fun x _ => by
          have h1 := (hψ3 1 (by norm_num) x).trans hκ
          rwa [norm_iteratedFDeriv_one] at h1) (mem_univ z) (mem_univ q)
    have h2 : ‖q - z‖ ≤ ‖s • ζ‖ + ‖(ψ q - q) - (ψ z - z)‖ := by
      have : q - z = s • ζ - ((ψ q - q) - (ψ z - z)) := by rw [hq]; ring
      rw [this]; exact norm_sub_le _ _
    have h3 : ‖s • ζ‖ < s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      exact mul_lt_of_lt_one_right hs0 (mem_ball_zero_iff.1 hζ)
    linarith
  have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ψ z + s • ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) := by
    intro ζ hζ
    obtain ⟨q, hq, hqz⟩ := hpt ζ hζ
    rw [← hq]; exact hψm q (hball q hqz).1
  set v : ℂ → V 1 := fun ζ => N⁻¹ • u (ψ z + s • ζ) with hv
  set φ : ℂ → ℂ := fun ζ => s⁻¹ • (ψ (z + s • ζ) - ψ z) with hφ
  have hAs : ContDiff ℝ ∞ (fun ζ : ℂ => ψ z + s • ζ) := contDiff_const.add (contDiff_id.const_smul s)
  have hAd : ∀ ζ, HasFDerivAt (fun ζ : ℂ => ψ z + s • ζ) (s • ContinuousLinearMap.id ℝ ℂ) ζ :=
    fun ζ => ((hasFDerivAt_id (𝕜 := ℝ) ζ).const_smul s).const_add _
  have hud : ∀ y ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), DifferentiableAt ℝ u y := fun y hy =>
    (hs.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have hNi : 0 < N⁻¹ := inv_pos.2 hN
  have hcd : ∀ ζ ∈ ball (0 : ℂ) 1, HasFDerivAt (fun ζ => u (ψ z + s • ζ))
      ((fderiv ℝ u (ψ z + s • ζ)).comp (s • ContinuousLinearMap.id ℝ ℂ)) ζ := fun ζ hζ =>
    ((hud _ (hmem ζ hζ)).hasFDerivAt).comp ζ (hAd ζ)
  refine ⟨v, φ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (hs.comp hAs.contDiffOn hmem).const_smul N⁻¹
  · have h1 : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (fun ζ => u (ψ z + s • ζ)) :=
      isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) (ball 0 1 \ Γ) (ball 0 1) u hhol
        (fun y hy => (jtilde_isAlmostComplexOn H hH J hJ).1.2.2 _ (hne y hy))
        (fun ζ => ψ z + s • ζ)
        (fun ζ hζ => ⟨by
          have : (fun ζ : ℂ => ψ z + s • ζ) = fun ζ => ψ z + (s : ℂ) * ζ := by
            funext x; rw [Complex.real_smul]
          rw [this]; fun_prop, hmem ζ hζ⟩)
    intro ζ hζ
    obtain ⟨h2, h3⟩ := h1 ζ hζ
    refine ⟨h2.const_smul N⁻¹, ?_⟩
    unfold JHolomorphic.dbarJ at h3 ⊢
    have h4 : fderiv ℝ v ζ = N⁻¹ • fderiv ℝ (fun ζ => u (ψ z + s • ζ)) ζ :=
      (h2.hasFDerivAt.const_smul N⁻¹).fderiv
    have h5 : Jtilde H J (v ζ) = Jtilde H J (u (ψ z + s • ζ)) := jtilde_smul_of_pos H hH J _ hNi
    rw [h4, h5, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.map_smul, ← smul_add, h3, smul_zero]
  · intro ζ hζ
    obtain ⟨q, hq, hqz⟩ := hpt ζ hζ
    obtain ⟨-, h1, h2, -⟩ := hball q hqz
    have h3 : v ζ = N⁻¹ • u (ψ q) := by simp only [hv, hq]
    have h4 : ‖v ζ‖ = N⁻¹ * ‖u (ψ q)‖ := by
      rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos hNi]
    have a1 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans h1)
    have a2 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans h2)
    have a3 : ‖u (ψ q)‖ ≤ 3 * N := by linarith [a1.2, a2.2]
    have a4 : 1 / 8 * N ≤ ‖u (ψ q)‖ := by linarith [a1.1, a2.1]
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_closedBall_zero_iff, h4, inv_mul_le_iff₀ hN]; linarith
    · rw [mem_ball_zero_iff, h4, inv_mul_lt_iff₀ hN] at h; linarith
  · intro ζ hζ
    obtain ⟨q, hq, hqz⟩ := hpt ζ hζ
    obtain ⟨hqm, -, -, h1⟩ := hball q hqz
    have h2 : fderiv ℝ v ζ = N⁻¹ • (fderiv ℝ u (ψ q)).comp (s • ContinuousLinearMap.id ℝ ℂ) := by
      rw [hq]; exact ((hcd ζ hζ).const_smul N⁻¹).fderiv
    have h3 : (fderiv ℝ u (ψ q)).comp (s • ContinuousLinearMap.id ℝ ℂ) = s • fderiv ℝ u (ψ q) :=
      ContinuousLinearMap.ext fun x => by simp
    rw [h2, h3, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hNi,
      abs_of_pos hs0, inv_mul_le_iff₀ hN]
    have h4 : fderiv ℝ (fun x => u (ψ x)) q = (fderiv ℝ u (ψ q)).comp (fderiv ℝ ψ q) :=
      ((hud _ (hψm q hqm)).hasFDerivAt.comp q
        ((hψs.differentiable (by simp)) q).hasFDerivAt).fderiv
    have h5 : ‖fderiv ℝ u (ψ q)‖ ≤
        ‖fderiv ℝ (fun x => u (ψ x)) q‖ + ‖fderiv ℝ u (ψ q)‖ * (1 / 2) := by
      have e1 : fderiv ℝ u (ψ q) = fderiv ℝ (fun x => u (ψ x)) q -
          (fderiv ℝ u (ψ q)).comp (fderiv ℝ ψ q - ContinuousLinearMap.id ℝ ℂ) := by
        rw [h4]; exact ContinuousLinearMap.ext fun x => by simp
      calc ‖fderiv ℝ u (ψ q)‖ = ‖fderiv ℝ (fun x => u (ψ x)) q -
          (fderiv ℝ u (ψ q)).comp (fderiv ℝ ψ q - ContinuousLinearMap.id ℝ ℂ)‖ := congrArg _ e1
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hψd q) (norm_nonneg _)))
    have h6 : s * ‖fderiv ℝ u (ψ q)‖ ≤ s * (2 * ‖fderiv ℝ (fun x => u (ψ x)) q‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0.le
    linarith
  · exact ((hψs.comp (contDiff_const.add (contDiff_id.const_smul s))).sub contDiff_const).const_smul _
  · simp [hφ]
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero]; simp [hφ]
    have hin : ((i : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hψi : ‖iteratedFDeriv ℝ i ψ z‖ ≤ 2 := by
      have e1 : iteratedFDeriv ℝ i ψ z = iteratedFDeriv ℝ i (fun x => ψ x - x) z +
          iteratedFDeriv ℝ i (fun x : ℂ => x) z := by
        have e2 : ψ = (fun x => ψ x - x) + fun x => x := by funext x; simp
        conv_lhs => rw [e2]
        exact iteratedFDeriv_add_apply ((hψs.sub contDiff_id).contDiffAt.of_le hin)
          (contDiff_id.contDiffAt)
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith [(hψ3 i hi z).trans hκ, secG_id i hi0 z]
    have e1 : φ = fun ζ => (fun y => s⁻¹ • (ψ y - ψ z)) (z + s • ζ) := rfl
    rw [e1, secG_scale (fun y => s⁻¹ • (ψ y - ψ z)) z hs0 i 0, smul_zero, add_zero]
    have e2 : iteratedFDeriv ℝ i (fun y => s⁻¹ • (ψ y - ψ z)) z = s⁻¹ • iteratedFDeriv ℝ i ψ z := by
      have e3 : iteratedFDeriv ℝ i (fun y => ψ y - ψ z) z = iteratedFDeriv ℝ i ψ z := by
        have h1 : iteratedFDeriv ℝ i (fun y => ψ y - ψ z) z =
            iteratedFDeriv ℝ i ψ z - iteratedFDeriv ℝ i (fun _ : ℂ => ψ z) z :=
          iteratedFDeriv_sub_apply (f := ψ) (g := fun _ => ψ z)
            (hψs.contDiffAt.of_le hin) contDiffAt_const
        rw [h1, iteratedFDeriv_const_of_ne hi0.ne']
        simp
      rw [← e3]
      exact iteratedFDeriv_const_smul_apply (a := s⁻¹)
        ((hψs.sub contDiff_const).contDiffAt.of_le hin)
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0)]
    have h1 : s ^ i * s⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hs0]
      calc s ^ i ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs1 hi0
        _ = s := pow_one s
    calc _ = (s ^ i * s⁻¹) * ‖iteratedFDeriv ℝ i ψ z‖ := by ring
      _ ≤ 1 * 2 := mul_le_mul h1 hψi (norm_nonneg _) zero_le_one
      _ = 2 := by norm_num
  · intro k
    have e1 : (fun ζ => v (φ ζ)) = fun ζ => (fun y => N⁻¹ • u (ψ y)) (z + s • ζ) := by
      funext ζ
      simp only [hv, hφ]
      rw [smul_inv_smul₀ hs0.ne', add_sub_cancel]
    have hz := hψm z (hball z (by rw [sub_self, norm_zero]; linarith)).1
    have hcz : ContDiffAt ℝ ∞ (fun y => u (ψ y)) z :=
      (hs.contDiffAt (hO.mem_nhds hz)).comp z hψs.contDiffAt
    have hin : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e2 : iteratedFDeriv ℝ k (fun y => N⁻¹ • u (ψ y)) z =
        N⁻¹ • iteratedFDeriv ℝ k (fun y => u (ψ y)) z :=
      iteratedFDeriv_const_smul_apply (a := N⁻¹) (hcz.of_le hin)
    rw [e1, secG_scale (fun y => N⁻¹ • u (ψ y)) z hs0 k 0, smul_zero, add_zero, e2, norm_smul,
      Real.norm_eq_abs, abs_of_pos hNi]
    field_simp

set_option maxHeartbeats 1600000 in
theorem exists_weighted_third_deriv_bound_of_close_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (r₁ : ℝ) (hr₁ : r₁ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ K : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ₀ →
      ∀ (Γ : Finset ℂ) (u : ℂ → V 1) (ψ : ℂ → ℂ),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u →
        ContDiff ℝ ∞ ψ → Function.Bijective ψ → ψ '' (Γ₀ : Set ℂ) = Γ →
        (∀ z : ℂ, r₁ ≤ ‖z‖ → ψ z = z) →
        (∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ₀) →
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖u (ψ z) - u₀ z‖ ≤ κ₀ * ‖u₀ z‖ ∧
          cylWeight Γ₀ z * ‖fderiv ℝ (fun x => u (ψ x)) z - fderiv ℝ u₀ z‖ ≤ κ₀ * ‖u₀ z‖) →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < κ₀) →
        ∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k (fun x => u (ψ x)) z‖ ≤ K * ‖u₀ z‖ := by
  classical
  obtain ⟨B₀, hB₀⟩ := exists_weight_mul_norm_fderiv_symplCoord_le H hH (J p₀) (hcomp p₀ hp₀) e z₀ _
    Γ₀ u₀ hu₀ hend₀
  obtain ⟨C, hC, hSC⟩ := exists_norm_sub_le_of_symplCoord_close H hH
  obtain ⟨hΓ₀, hs₀, hne₀, -, -, c₁, hc₁⟩ := hu₀
  set T : ℝ := 2 ^ Γ₀.card with hT
  have hT1 : 1 ≤ T := one_le_pow₀ one_le_two
  have hT0 : 0 < T := by linarith
  set B : ℝ := max B₀ 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hcl : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ closedBall 0 1 \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  set F₀ : ℂ → ℝ × V 1 := fun y => symplCoord H (u₀ y) with hF₀
  have hF₀d : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), DifferentiableAt ℝ F₀ x := fun x hx =>
    ((secS_contDiffAt H hH (hne₀ x (hcl hx))).comp x
      ((hs₀.mono hcl).contDiffAt (hO.mem_nhds hx))).differentiableAt (by simp)
  have hF₀b : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ x * ‖fderiv ℝ F₀ x‖ ≤ B :=
    fun x hx => (hB₀ x hx).trans (le_max_left _ _)
  have hwpos : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), 0 < cylWeight Γ₀ x := fun x hx =>
    Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun h => hx.2 (h ▸ hw))
  have hNpos : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), 0 < ‖u₀ x‖ := fun x hx =>
    norm_pos_iff.2 (hne₀ x (hcl hx))
  -- weighted bound for `Du₀`
  have hDu₀ : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ x * ‖fderiv ℝ u₀ x‖ ≤ C * B * ‖u₀ x‖ := by
    intro x hx
    have h0 : fderiv ℝ (fun _ : ℂ => symplCoord H (u₀ x)) x = 0 := by simp
    have h1 := (hSC (fun _ => u₀ x) u₀ x 0 ‖fderiv ℝ F₀ x‖ ‖fderiv ℝ F₀ x‖ (hne₀ x (hcl hx))
      (hne₀ x (hcl hx)) (differentiableAt_const _) (hF₀d x hx) (by norm_num) (by rw [dist_self])
      (by rw [h0, zero_sub, norm_neg]) le_rfl).2
    have h2 : fderiv ℝ (fun _ : ℂ => u₀ x) x = 0 := by simp
    rw [h2, zero_sub, norm_neg, mul_zero, add_zero] at h1
    calc _ ≤ cylWeight Γ₀ x * (C * ‖fderiv ℝ F₀ x‖ * ‖u₀ x‖) :=
          mul_le_mul_of_nonneg_left h1 (hwpos x hx).le
      _ = C * (cylWeight Γ₀ x * ‖fderiv ℝ F₀ x‖) * ‖u₀ x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF₀b x hx) hC.le)
          (norm_nonneg _)
  have hCB : 0 ≤ C * B := by positivity
  ------------------------------------------------------------------ the boundary region
  obtain ⟨a, ha, hal⟩ := secS_pos Γ₀ (fun w => 1 - ‖w‖) fun w hw => by
    have := mem_ball_zero_iff.1 (hΓ₀ hw); linarith
  set r₂ : ℝ := max r₁ (1 - a / 2) with hr₂
  have hr₂1 : r₂ < 1 := max_lt hr₁ (by linarith)
  have hfar : ∀ z : ℂ, r₂ ≤ ‖z‖ → ∀ v ∈ Γ₀, a / 2 ≤ ‖z - v‖ := fun z hz v hv => by
    have h1 := hal v hv
    have h2 := norm_sub_norm_le z v
    have h3 := (le_max_right r₁ (1 - a / 2)).trans hz
    linarith
  have hfar' : ∀ z : ℂ, r₂ ≤ ‖z‖ → z ∉ (Γ₀ : Set ℂ) := fun z hz h => by
    have := hfar z hz z h
    rw [sub_self, norm_zero] at this; linarith
  set A : Set ℂ := closedBall (0 : ℂ) 1 ∩ {z | r₂ ≤ ‖z‖} with hA
  have hAc : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hAs : A ⊆ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := fun z hz => ⟨hz.1, hfar' z hz.2⟩
  obtain ⟨U, hU⟩ := hAc.exists_bound_of_continuousOn (hs₀.continuousOn.mono hAs)
  obtain ⟨m₀, hm₀, hml⟩ : ∃ m₀ > 0, ∀ z ∈ A, m₀ ≤ ‖u₀ z‖ := by
    rcases A.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; simp⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hAc.exists_isMinOn h (hs₀.continuousOn.mono hAs).norm
      exact ⟨‖u₀ x₀‖, norm_pos_iff.2 (hne₀ _ (hAs hx₀)), fun y hy => hmin hy⟩
  set mw : ℝ := (a / 2) ^ Γ₀.card with hmw
  have hmw0 : 0 < mw := by rw [hmw]; positivity
  have hwA : ∀ z : ℂ, r₂ ≤ ‖z‖ → mw ≤ cylWeight Γ₀ z := fun z hz => by
    unfold cylWeight
    rw [hmw, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) (hfar z hz)
  -- the boundary curve stays in a compact set
  obtain ⟨hc₁e, hc₁c, hc₁p, hc₁0, -⟩ := hc₁
  have hc₁c' : Continuous c₁ := by
    have : c₁ = fun t => (c₁ t - z₀) + z₀ := by funext t; ring
    rw [this]; exact hc₁c.add continuous_const
  set K₁ : Set ℂ := c₁ '' Icc 0 1 with hK₁
  have hK₁c : IsCompact K₁ := isCompact_Icc.image hc₁c'
  have hK₁m : ∀ t, c₁ t ∈ K₁ := fun t => by
    obtain ⟨y, hy, hye⟩ := hc₁p.exists_mem_Ico₀ one_pos t
    exact ⟨y, ⟨hy.1, hy.2.le⟩, (sub_left_inj.1 hye).symm⟩
  have hK₁O : K₁ ⊆ ball (0 : ℂ) ρ ∩ {z₀}ᶜ := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨(hc₁e t).1, fun h => hc₁0 t (sub_eq_zero.2 h)⟩
  obtain ⟨η, hη, hηK⟩ := hK₁c.exists_cthickening_subset_open
    (isOpen_ball.inter isOpen_compl_singleton) hK₁O
  set K : Set ℂ := cthickening η K₁ with hK
  have hKc : IsCompact K := hK₁c.cthickening
  obtain ⟨κ₁, hκ₁, r₃, hr₃, M₁, hbdy⟩ := exists_bound_iteratedFDeriv_jtilde_family_near_sphere H hH e ρ
    he J δ hcomp hsmooth p₀ hp₀ K hKc (fun z hz => (hηK hz).1)
    (fun z hz h => (hηK hz).2 ((hz₀.2.1 z (hηK hz).1).1 h)) r₂ hr₂1 ((1 + C * B) * |U| / mw) 3
  ------------------------------------------------------------------ the interior region
  have hK₀c : IsCompact (closedBall (0 : V 1) 3 \ ball 0 (1 / 8)) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  set B₁ : ℝ := 1 + C * B with hB₁
  obtain ⟨κ₂, hκ₂, M₂, hint⟩ := exists_bound_iteratedFDeriv_jtilde_family H hH J δ hcomp hsmooth p₀ hp₀
    (closedBall (0 : V 1) 3 \ ball 0 (1 / 8)) hK₀c (fun h => h.2 (mem_ball_self (by norm_num))) B₁ 3
  choose Mc hMc using fun i : ℕ =>
    exists_bound_iteratedFDerivWithin_comp (X := ℂ) (Y := ℂ) (Z := V 1) i M₂ 2
  set Mc' : ℝ := ∑ i ∈ Finset.range 4, |Mc i| with hMc'
  set r₄ : ℝ := max r₂ r₃ with hr₄
  have hr₄1 : r₄ < 1 := max_lt hr₂1 hr₃
  set c : ℝ := min (min (1 / (4 * T)) ((1 - r₄) / (2 * T))) (1 / (4 * T * (B + 1) * (C + 1))) with hc
  have hc0 : 0 < c := by
    have : 0 < 1 - r₄ := by linarith
    rw [hc]; positivity
  have hcT : c * T ≤ 1 / 4 := by
    have : c ≤ 1 / (4 * T) := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hcr : 2 * (c * T) ≤ 1 - r₄ := by
    have : c ≤ (1 - r₄) / (2 * T) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hcB : 4 * T * c * ((B + 1) * (C + 1)) ≤ 1 := by
    have : c ≤ 1 / (4 * T * (B + 1) * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hc1 : c ≤ 1 := by nlinarith
  have hMc0 : 0 ≤ Mc' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨min (min κ₁ κ₂) (min η (1 / 2)), by positivity, (c ^ 3)⁻¹ * Mc' + T ^ 3 * |M₁| / m₀, ?_⟩
  intro p hp hpp Γ u ψ hu hψs hψb hψΓ hψ1 hψ3 hclose hbd k hk z hz
  set κ₀ : ℝ := min (min κ₁ κ₂) (min η (1 / 2)) with hκ₀
  have hκ₀1 : κ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hΓ, hs, hne, hhol, -, -⟩ := hu
  have hclΓ : ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆ closedBall 0 1 \ (Γ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  have hψball : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ψ x ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) := by
    intro x hx
    refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
    · by_contra h
      push Not at h
      have h1 := hψb.1 (hψ1 (ψ x) (hr₁.le.trans h))
      rw [h1] at h
      exact absurd (mem_ball_zero_iff.1 hx.1) (not_lt.2 h)
    · rw [← hψΓ] at h
      obtain ⟨w, hw, h1⟩ := h
      exact hx.2 (hψb.1 h1 ▸ hw)
  have hDuψ : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ x * ‖fderiv ℝ (fun x => u (ψ x)) x‖ ≤ B₁ * ‖u₀ x‖ := by
    intro x hx
    have h1 := (hclose x hx).2
    have h2 := hDu₀ x hx
    have h3 : ‖fderiv ℝ (fun x => u (ψ x)) x‖ ≤
        ‖fderiv ℝ (fun x => u (ψ x)) x - fderiv ℝ u₀ x‖ + ‖fderiv ℝ u₀ x‖ := norm_le_norm_sub_add _ _
    have h4 := mul_le_mul_of_nonneg_left h3 (hwpos x hx).le
    have h5 := mul_le_mul_of_nonneg_right hκ₀1 (norm_nonneg (u₀ x))
    have h6 := norm_nonneg (u₀ x)
    rw [hB₁, add_mul, one_mul]
    linarith
  have hwz := hwpos z hz
  have hwT : cylWeight Γ₀ z ≤ T := secG_upper' hΓ₀ hz.1
  have hNz := hNpos z hz
  have hfirst : 0 ≤ (c ^ 3)⁻¹ * Mc' := by positivity
  have hsecond : 0 ≤ T ^ 3 * |M₁| / m₀ := by positivity
  rcases lt_or_ge r₄ ‖z‖ with hzr | hzr
  · -- near the boundary circle
    have hz1 := mem_ball_zero_iff.1 hz.1
    have hid : ∀ y : ℂ, r₂ ≤ ‖y‖ → ψ y = y := fun y hy => hψ1 y ((le_max_left _ _).trans hy)
    have hΓfar : ∀ y : ℂ, r₂ ≤ ‖y‖ → y ∉ (Γ : Set ℂ) := fun y hy h => by
      rw [← hψΓ] at h
      obtain ⟨w, hw, h1⟩ := h
      have : w = y := hψb.1 (h1.trans (hid y hy).symm)
      exact hfar' y hy (this ▸ hw)
    have hev : ∀ y : ℂ, r₂ < ‖y‖ → (fun x => u (ψ x)) =ᶠ[𝓝 y] u := fun y hy => by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx
      rw [hid x (le_of_lt hx)]
    have hbound := hbdy p hp (hpp.trans_le ((min_le_left _ _).trans (min_le_left _ _))) u
      (hs.mono fun y hy => ⟨mem_closedBall_zero_iff.2 hy.2, hΓfar y hy.1.le⟩)
      (fun y hy => hhol y ⟨mem_ball_zero_iff.2 hy.2, hΓfar y hy.1.le⟩)
      (by
        intro y hy
        obtain ⟨cu, c₀, hcu, hc₀, hd⟩ := hbd
        obtain ⟨t, ht⟩ : ∃ t, ccwLoop 1 t = y := by
          refine ⟨Complex.arg y / (2 * π), ?_⟩
          have h1 := Complex.norm_mul_exp_arg_mul_I y
          rw [mem_sphere_zero_iff_norm.1 hy] at h1
          unfold ccwLoop
          rw [mul_div_cancel₀ _ (by positivity)]
          exact h1
        have h1 : c₀ t = c₁ t := he.2.2.2.1 (hc₀.1 t).1 (hc₁e t).1
          ((hc₀.1 t).2.symm.trans (hc₁e t).2)
        refine ⟨cu t, ?_, by rw [← (hcu.1 t).2, ht]⟩
        refine mem_cthickening_of_dist_le _ (c₁ t) _ _ (hK₁m t) ?_
        rw [← h1]
        exact (hd t).le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by
        intro y hy hy1
        have hyO : y ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := ⟨mem_ball_zero_iff.2 hy1, hfar' y hy.le⟩
        have h1 := hDuψ y hyO
        rw [(hev y hy).fderiv_eq] at h1
        rw [le_div_iff₀ hmw0]
        have h2 : ‖u₀ y‖ ≤ |U| :=
          (hU y ⟨mem_closedBall_zero_iff.2 hy1.le, hy.le⟩).trans (le_abs_self _)
        have h3 := mul_le_mul_of_nonneg_left (hwA y hy.le) (norm_nonneg (fderiv ℝ u y))
        have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ B₁)
        linarith)
      k hk
    have hzc : ‖iteratedFDeriv ℝ k (fun x => u (ψ x)) z‖ ≤ |M₁| := by
      rw [((hev z ((le_max_left _ _).trans_lt hzr)).iteratedFDeriv ℝ k).eq_of_nhds]
      exact (hbound z ((le_max_right _ _).trans hzr.le) hz1).trans (le_abs_self _)
    have hm := hml z ⟨ball_subset_closedBall hz.1, (le_max_left _ _).trans hzr.le⟩
    have h1 : cylWeight Γ₀ z ^ k ≤ T ^ 3 := (pow_le_pow_left₀ hwz.le hwT k).trans
      (pow_le_pow_right₀ hT1 hk)
    calc _ ≤ T ^ 3 * |M₁| := mul_le_mul h1 hzc (norm_nonneg _) (by positivity)
      _ = T ^ 3 * |M₁| / m₀ * m₀ := by field_simp
      _ ≤ T ^ 3 * |M₁| / m₀ * ‖u₀ z‖ := mul_le_mul_of_nonneg_left hm hsecond
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · -- away from the boundary circle
    set s : ℝ := c * cylWeight Γ₀ z with hsd
    have hs0 : 0 < s := mul_pos hc0 hwz
    have hscT : s ≤ c * T := mul_le_mul_of_nonneg_left hwT hc0.le
    have hs1 : s ≤ 1 := by linarith
    have hgeo : ∀ q : ℂ, ‖q - z‖ < 2 * s → q ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
        cylWeight Γ₀ z ≤ T * cylWeight Γ₀ q := by
      intro q hq
      have h1 : ∀ v ∈ Γ₀, ‖z - v‖ ≤ 2 * ‖q - v‖ := fun v hv => by
        have h2 := mul_le_mul_of_nonneg_left (secG_upper hΓ₀ hv hz.1) hc0.le
        have h3 := mul_le_mul_of_nonneg_right hcT (norm_nonneg (z - v))
        have h4 : ‖z - v‖ ≤ ‖q - v‖ + ‖q - z‖ := by
          rw [show z - v = (q - v) - (q - z) by ring]; exact norm_sub_le _ _
        have h5 : s ≤ 1 / 4 * ‖z - v‖ := by
          rw [hsd]; refine h2.trans (le_trans (le_of_eq ?_) h3); rw [hT]; ring
        linarith
      refine ⟨⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩, secG_compare h1⟩
      · have h2 := norm_sub_norm_le q z
        linarith
      · have h2 := h1 q h
        rw [sub_self, norm_zero, mul_zero] at h2
        exact hz.2 ((sub_eq_zero.1 (norm_le_zero_iff.1 h2)) ▸ h)
    have hballz : ∀ q, ‖q - z‖ < 2 * s → ‖u₀ q - u₀ z‖ ≤ 1 / 2 * ‖u₀ z‖ := by
      intro q hq
      have h1 : ‖F₀ q - F₀ z‖ ≤ T * B / cylWeight Γ₀ z * ‖q - z‖ :=
        (convex_ball z (2 * s)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun x hx => hF₀d x (hgeo x (by rwa [mem_ball, dist_eq_norm] at hx)).1)
          (fun x hx => by
            obtain ⟨h2, h3⟩ := hgeo x (by rwa [mem_ball, dist_eq_norm] at hx)
            rw [le_div_iff₀ hwz]
            have h4 := mul_le_mul_of_nonneg_left (hF₀b x h2) hT0.le
            have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (fderiv ℝ F₀ x))
            linarith)
          (mem_ball_self (by linarith)) (by rw [mem_ball, dist_eq_norm]; exact hq)
      set η₁ : ℝ := 2 * T * B * c with hη₁
      have h2 : ‖F₀ q - F₀ z‖ ≤ η₁ := by
        refine h1.trans ((mul_le_mul_of_nonneg_left hq.le (by positivity)).trans (le_of_eq ?_))
        rw [hη₁, hsd]; field_simp
      have hη₁0 : 0 ≤ η₁ := by rw [hη₁]; positivity
      have h3 : 2 * η₁ * (C + 1) ≤ 1 := by
        refine le_trans ?_ hcB
        have : 0 ≤ 4 * T * c * (C + 1) := by positivity
        rw [hη₁]; linarith
      have hCη : 0 ≤ C * η₁ := by positivity
      have h4 := (hSC u₀ (fun _ => u₀ z) q η₁ ‖fderiv ℝ F₀ q‖ 0 (hne₀ q (hcl (hgeo q hq).1))
        (hne₀ z (hcl hz)) (hF₀d q (hgeo q hq).1) (differentiableAt_const _) (by linarith)
        (by rw [dist_eq_norm]; exact h2) (by simp [hF₀]) (by simp)).1
      exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    obtain ⟨v, φ, ⟨hv1, hv2, hv3, hv4⟩, hφs, hφ0, hφb, hfin⟩ := secG_interior H hH (J p) (hcomp p hp)
      Γ₀ Γ u₀ u ψ κ₀ B₁ hκ₀1 (hs.mono hclΓ) hhol (fun y hy => hne y (hclΓ hy)) hψs hψb
      hψball hψ3 z s hs0 hs1 hNz (fun q hq => by
        obtain ⟨h1, h2⟩ := hgeo q hq
        have h3 := hballz q hq
        refine ⟨h1, h3, (hclose q h1).1.trans (mul_le_mul_of_nonneg_right hκ₀1 (norm_nonneg _)), ?_⟩
        have h4 := hDuψ q h1
        have h5 : ‖u₀ q‖ ≤ 3 / 2 * ‖u₀ z‖ := by
          have := norm_sub_norm_le (u₀ q) (u₀ z); linarith
        set X := ‖fderiv ℝ (fun x => u (ψ x)) q‖ with hX
        have hX0 : 0 ≤ X := norm_nonneg _
        have hB₁0 : 0 ≤ B₁ := by positivity
        calc 2 * s * X ≤ 2 * (c * (T * cylWeight Γ₀ q)) * X := by
              refine mul_le_mul_of_nonneg_right ?_ hX0
              rw [hsd]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc0.le) zero_le_two
          _ = 2 * (c * T) * (cylWeight Γ₀ q * X) := by ring
          _ ≤ 2 * (c * T) * (B₁ * (3 / 2 * ‖u₀ z‖)) := mul_le_mul_of_nonneg_left
              (h4.trans (mul_le_mul_of_nonneg_left h5 hB₁0)) (by positivity)
          _ ≤ 1 / 2 * (B₁ * (3 / 2 * ‖u₀ z‖)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ B₁ * ‖u₀ z‖ := by
              have : 0 ≤ B₁ * ‖u₀ z‖ := by positivity
              linarith)
    have hvb := hint p hp (hpp.trans_le ((min_le_left _ _).trans (min_le_right _ _))) v
      (hv1.of_le (by exact_mod_cast le_top)) hv2 hv3 hv4
    have hkt : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hso : IsOpen (φ ⁻¹' ball 0 1) := isOpen_ball.preimage hφs.continuous
    have h0s : (0 : ℂ) ∈ φ ⁻¹' ball 0 1 := by
      rw [mem_preimage, hφ0]; exact mem_ball_self one_pos
    have hcmp := hMc k v φ (φ ⁻¹' ball 0 1) (ball 0 1) hso.uniqueDiffOn isOpen_ball.uniqueDiffOn
      (hv1.of_le hkt) (hφs.contDiffOn.of_le hkt) (mapsTo_preimage _ _) 0 h0s
      (fun i hi => by
        rw [hφ0, iteratedFDerivWithin_of_isOpen i isOpen_ball (mem_ball_self one_pos)]
        exact hvb i (hi.trans hk))
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i hso h0s]; exact hφb i (hi.trans hk))
    rw [iteratedFDerivWithin_of_isOpen k hso h0s] at hcmp
    have hMck : Mc k ≤ Mc' := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |Mc i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega)))
    have h1 := hfin k
    rw [hsd, mul_pow] at h1
    have h2 : c ^ k * (cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k (fun x => u (ψ x)) z‖) ≤
        ‖u₀ z‖ * Mc' := by
      rw [← mul_assoc, h1]
      exact mul_le_mul_of_nonneg_left (hcmp.trans hMck) hNz.le
    have h3 : c ^ 3 ≤ c ^ k := pow_le_pow_of_le_one hc0.le hc1 hk
    have hW0 : 0 ≤ cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k (fun x => u (ψ x)) z‖ := by positivity
    have h4 := (mul_le_mul_of_nonneg_right h3 hW0).trans h2
    have h5 : cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k (fun x => u (ψ x)) z‖ ≤
        (c ^ 3)⁻¹ * (‖u₀ z‖ * Mc') := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]; exact h4
    refine h5.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hsecond) (norm_nonneg _)))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (r₁ : ℝ) (hr₁ : r₁ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ K : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ₀ →
      ∀ (Γ : Finset ℂ) (u : ℂ → V 1) (ψ : ℂ → ℂ),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u →
        ContDiff ℝ ∞ ψ → Function.Bijective ψ → ψ '' (Γ₀ : Set ℂ) = Γ →
        (∀ z : ℂ, r₁ ≤ ‖z‖ → ψ z = z) →
        (∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ₀) →
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖u (ψ z) - u₀ z‖ ≤ κ₀ * ‖u₀ z‖ ∧
          cylWeight Γ₀ z * ‖fderiv ℝ (fun x => u (ψ x)) z - fderiv ℝ u₀ z‖ ≤ κ₀ * ‖u₀ z‖) →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < κ₀) →
        ∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k (fun x => u (ψ x)) z‖ ≤ K * ‖u₀ z‖ :=
  exists_weighted_third_deriv_bound_of_close_puncturedDisk_aux H hH e ρ he z₀ hz₀ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hu₀ hend₀ r₁ hr₁
