-- Prove2me | solution 2 for FiniteEnergyPlane.exists_eq_shiftA_comp_affine_of_isPageFamilyOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-08T06:32:41.523794+00:00
-- url     : https://prove2.me/submissions/753c7082-88d0-49d9-b9f9-2cdca1a7d880

import Definitions.hex_62.hex_74.Def_FiniteEnergyPlane_OpenBook
import Theorems.hex_21.hex_68.Thm_FiniteEnergyPlane_isFastPlane_immersion_transverse
import Theorems.hex_b2.hex_62.Thm_FiniteEnergyPlane_exists_exp_smul_eq_of_tendstoCInftyLocOn
import Theorems.hex_41.hex_95.Thm_FiniteEnergyPlane_tendsto_comp_of_tendstoCInftyLocOn
import Theorems.hex_23.hex_88.Thm_FiniteEnergyPlane_tendsto_of_tendsto_apply_of_injective
import Theorems.hex_70.hex_c2.Thm_FiniteEnergyPlane_proj_not_mem_range_of_isFastPlane
import Theorems.hex_f4.hex_db.Thm_FiniteEnergyPlane_range_eq_or_disjoint_of_isFastPlane
import Theorems.hex_01.hex_9c.Thm_FiniteEnergyPlane_exists_shiftA_comp_affine_of_range_eq
import Theorems.hex_dc.hex_7c.Thm_FiniteEnergyPlane_injective_proj_of_isEmbeddedPlane
import Theorems.hex_24.hex_a7.Thm_FiniteEnergyPlane_proj_aCoord_exp_smul

open Filter Topology FiniteEnergyPlane

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (l : ℕ) (hl : 1 ≤ l) (I : Set ℝ) (hI : IsOpen I) (U : ℝ × ℂ → V 1)
    (hU : IsPageFamilyOn H J P γ y l I U) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (v : ℕ → ℂ → V 1)
    (hv : ∀ k, IsFastPlane H J (v k) ∧ IsNondegenerateEnd H (v k) cylInf P 1 ∧
      IsEmbeddedPlane (v k))
    (hvlim : JHolomorphic.TendstoCInftyLocOn v (fun z => U (t₀, z)) Set.univ) :
    ∃ (A B : ℕ → ℂ) (r t : ℕ → ℝ), Tendsto A atTop (𝓝 1) ∧ Tendsto B atTop (𝓝 0) ∧
      Tendsto r atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 t₀) ∧
      ∀ᶠ k in atTop, t k ∈ I ∧ ∀ z, U (t k, z) = shiftA (r k) (v k) (A k * z + B k) := by
  set u₀ : ℂ → V 1 := fun z => U (t₀, z) with hu₀def
  have hm₀ := hU.2 t₀ ht₀
  have hf₀ : IsFastPlane H J u₀ := hm₀.1.1
  have hu₀c : ContDiff ℝ 1 u₀ := (contDiffOn_univ.1 hf₀.1.1).of_le (by exact_mod_cast le_top)
  have hvc : ∀ k, ContDiff ℝ 1 (v k) := fun k =>
    (contDiffOn_univ.1 (hv k).1.1.1).of_le (by exact_mod_cast le_top)
  -- Steps 1–2: `vₖ` meets an `ℝ`-translate of the trajectory: `e^{2sₖ} vₖ(zₖ) = y(tₖ)`
  obtain ⟨s, zz, t, hs0, hz0, ht0, hyx⟩ := exists_exp_smul_eq_of_tendstoCInftyLocOn H hH u₀ hu₀c
    y hy t₀ hm₀.1.2.2.1 (isFastPlane_immersion_transverse H hH J hJ u₀ hf₀ 0) v hvc hvlim
  have hgood : ∀ᶠ k in atTop, t k ∈ I ∧ Real.exp (2 * s k) • v k (zz k) = y (t k) :=
    (ht0.eventually (hI.mem_nhds ht₀)).and hyx
  -- Step 3: the leaf `U(tₖ, ·)` and `vₖ` share a point, hence an affine relation (Lemmas 6.23, 6.25)
  have hex : ∀ k, ∃ c : ℝ, ∃ A B : ℂ, (t k ∈ I ∧ Real.exp (2 * s k) • v k (zz k) = y (t k)) →
      A ≠ 0 ∧ ∀ z, U (t k, A * z + B) = shiftA c (v k) z := by
    intro k
    by_cases hk : t k ∈ I ∧ Real.exp (2 * s k) • v k (zz k) = y (t k)
    · obtain ⟨hkI, hke⟩ := hk
      obtain ⟨⟨hfk, hnk, hk0⟩, hek⟩ := hU.2 (t k) hkI
      obtain ⟨hfv, hnv, hev⟩ := hv k
      have hmem1 : proj H (y (t k)) ∈ Set.range (proj H ∘ fun z => U (t k, z)) :=
        ⟨0, by simp only [Function.comp_apply, show U (t k, 0) = y (t k) from hk0.1]⟩
      have hmem2 : proj H (y (t k)) ∈ Set.range (proj H ∘ v k) :=
        ⟨zz k, by
          simp only [Function.comp_apply]
          rw [← hke, (proj_aCoord_exp_smul H hH (s k) _ (hfv.1.2.1 _ (Set.mem_univ _))).1]⟩
      rcases range_eq_or_disjoint_of_isFastPlane H hH J hJ P _ _ hfk hnk hek hfv hnv hev
          (proj_not_mem_range_of_isFastPlane H hH J hJ P hcz _ hfk hnk hek)
          (proj_not_mem_range_of_isFastPlane H hH J hJ P hcz _ hfv hnv hev) with hr | hr
      · obtain ⟨c, A, B, hA, hAB⟩ :=
          exists_shiftA_comp_affine_of_range_eq H hH J hJ P hcz _ _ hfk hnk hek hfv hnv hev hr
        exact ⟨c, A, B, fun _ => ⟨hA, hAB⟩⟩
      · exact absurd (Set.disjoint_left.1 hr hmem1) (not_not.2 hmem2)
    · exact ⟨0, 1, 0, fun h => absurd h hk⟩
  choose c A B hcAB using hex
  set A' : ℕ → ℂ := fun k => (A k)⁻¹ with hA'
  set B' : ℕ → ℂ := fun k => -B k * (A k)⁻¹ with hB'
  have hrel : ∀ᶠ k in atTop, t k ∈ I ∧
      ∀ z, U (t k, z) = shiftA (c k) (v k) (A' k * z + B' k) := by
    filter_upwards [hgood] with k hk
    obtain ⟨hA0, hAB⟩ := hcAB k hk
    refine ⟨hk.1, fun z => ?_⟩
    rw [← hAB (A' k * z + B' k)]
    congr 2
    simp only [hA', hB']
    field_simp
    ring
  -- Step 4: at `z = 0`, injectivity of `proj ∘ vₖ` gives `B'ₖ = zₖ` and `cₖ = sₖ`
  have hBc : ∀ᶠ k in atTop, B' k = zz k ∧ c k = s k := by
    filter_upwards [hgood, hrel] with k hk hkr
    have hr0 := hkr.2 0
    rw [mul_zero, zero_add, show U (t k, 0) = y (t k) from (hU.2 (t k) hk.1).1.2.2.1] at hr0
    have e1 := proj_aCoord_exp_smul H hH (c k) _ ((hv k).1.1.2.1 (B' k) (Set.mem_univ _))
    have e2 := proj_aCoord_exp_smul H hH (s k) _ ((hv k).1.1.2.1 (zz k) (Set.mem_univ _))
    have hpt : Real.exp (2 * c k) • v k (B' k) = Real.exp (2 * s k) • v k (zz k) := by
      rw [hk.2]; exact hr0.symm
    have hproj : proj H (v k (B' k)) = proj H (v k (zz k)) := by rw [← e1.1, ← e2.1, hpt]
    have hBz : B' k = zz k :=
      injective_proj_of_isEmbeddedPlane H hH J hJ P (v k) (hv k).1 (hv k).2.1 (hv k).2.2 hproj
    refine ⟨hBz, ?_⟩
    have ha := congrArg (aCoord H) hpt
    rw [e1.2, e2.2, hBz] at ha
    linarith
  have hB0 : Tendsto B' atTop (𝓝 0) := hz0.congr' (hBc.mono fun k hk => hk.1.symm)
  have hc0 : Tendsto c atTop (𝓝 0) := hs0.congr' (hBc.mono fun k hk => hk.2.symm)
  -- Step 5: differentiating the relation at `0` gives `A'ₖ → 1`
  have hA1 : Tendsto A' atTop (𝓝 1) := by
    have hl0 : (l : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    have hopen : IsOpen (I ×ˢ (Set.univ : Set ℂ)) := hI.prod isOpen_univ
    have hslice : ∀ τ ∈ I, fderiv ℝ (fun z => U (τ, z)) 0 1 = fderiv ℝ U (τ, 0) (0, 1) := by
      intro τ hτ
      have hd : DifferentiableAt ℝ U (τ, 0) :=
        (hU.1.contDiffAt (hopen.mem_nhds ⟨hτ, Set.mem_univ _⟩)).differentiableAt hl0
      have h' : HasFDerivAt (fun z => U (τ, z))
          ((fderiv ℝ U (τ, 0)).comp ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ))) 0 :=
        hd.hasFDerivAt.comp (0 : ℂ) ((hasFDerivAt_const τ 0).prodMk (hasFDerivAt_id 0))
      rw [h'.fderiv]
      simp
    have hU1 : Tendsto (fun k => fderiv ℝ U (t k, 0) (0, 1)) atTop
        (𝓝 (fderiv ℝ U (t₀, 0) (0, 1))) :=
      ((ContinuousLinearMap.apply ℝ (V 1) ((0 : ℝ), (1 : ℂ))).continuous.tendsto _).comp
        (((hU.1.continuousOn_fderiv_of_isOpen hopen (by exact_mod_cast hl)).continuousAt
          (hopen.mem_nhds ⟨ht₀, Set.mem_univ _⟩)).tendsto.comp
          (ht0.prodMk_nhds tendsto_const_nhds))
    have hMk1 : ∀ᶠ k in atTop, Real.exp (2 * c k) • fderiv ℝ (v k) (B' k) (A' k) =
        fderiv ℝ U (t k, 0) (0, 1) := by
      filter_upwards [hrel] with k hk
      rw [← hslice (t k) hk.1]
      have hfun : (fun z => U (t k, z)) =
          fun z => Real.exp (2 * c k) • v k (A' k * z + B' k) := funext hk.2
      have hg : HasFDerivAt (fun z : ℂ => A' k * z + B' k)
          (ContinuousLinearMap.mul ℝ ℂ (A' k)) 0 :=
        ((ContinuousLinearMap.mul ℝ ℂ (A' k)).hasFDerivAt).add_const (B' k)
      have hvk : HasFDerivAt (v k) (fderiv ℝ (v k) (B' k)) (A' k * 0 + B' k) := by
        rw [mul_zero, zero_add]
        exact ((hvc k).differentiable (by norm_num) _).hasFDerivAt
      have hcomp : HasFDerivAt (fun z => Real.exp (2 * c k) • v k (A' k * z + B' k))
          (Real.exp (2 * c k) • (fderiv ℝ (v k) (B' k)).comp
            (ContinuousLinearMap.mul ℝ ℂ (A' k))) 0 :=
        (hvk.comp (0 : ℂ) hg).const_smul (Real.exp (2 * c k))
      rw [hfun, hcomp.fderiv]
      simp
    have he : Tendsto (fun k => Real.exp (2 * c k)) atTop (𝓝 1) := by
      have hcont : Continuous (fun x : ℝ => Real.exp (2 * x)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have := (hcont.tendsto 0).comp hc0
      simp only [mul_zero, Real.exp_zero] at this
      exact this
    have hMk : Tendsto (fun k => Real.exp (2 * c k) • fderiv ℝ (v k) (B' k)) atTop
        (𝓝 (fderiv ℝ u₀ 0)) := by
      simpa using he.smul (tendsto_comp_of_tendstoCInftyLocOn isOpen_univ hvlim
        hu₀c.contDiffOn (Set.mem_univ 0) hB0).2
    refine tendsto_of_tendsto_apply_of_injective (fderiv ℝ u₀ 0) (hm₀.2.2 0) _ hMk A' 1 ?_
    rw [hslice t₀ ht₀]
    exact hU1.congr' (hMk1.mono fun k hk => by rw [← hk]; rfl)
  exact ⟨A', B', c, t, hA1, hB0, hc0, ht0, hrel⟩
