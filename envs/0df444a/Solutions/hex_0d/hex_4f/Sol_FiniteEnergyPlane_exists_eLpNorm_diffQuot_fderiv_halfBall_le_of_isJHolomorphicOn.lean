-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eLpNorm_diffQuot_fderiv_halfBall_le_of_isJHolomorphicOn
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T17:44:05.646005+00:00
-- url     : https://prove2.me/submissions/57a0ffa1-1a9b-41f4-9cd6-5da9a5d5fe8e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_57.hex_ec.Thm_JHolomorphic_eLpNorm_partials_le_halfPlane_of_hasCompactSupport
import Theorems.hex_3e.hex_b7.Thm_JHolomorphic_enorm_le_halfPlane_of_tsupport_subset_ball
import Theorems.hex_3e.hex_cb.Thm_FiniteEnergyPlane_exists_eLpNorm_diffQuot_partials_halfBall_le_of_add_eq_zero
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Real



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

theorem exists_eLpNorm_diffQuot_fderiv_halfBall_le_of_isJHolomorphicOn_glue {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (L : Submodule ℝ E) (ρ : ℝ) (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (x₀ : ℝ) (hx₀ : |x₀| < ρ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) 1 - fderiv ℝ u z 1)) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) +
        eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) Complex.I - fderiv ℝ u z Complex.I))
          (ENNReal.ofReal p) (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) ≤
        ENNReal.ofReal C := by
  have hx₀n : ‖((x₀ : ℝ) : ℂ)‖ = |x₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hx₀D : ((x₀ : ℝ) : ℂ) ∈ {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} :=
    ⟨by rw [hx₀n]; exact hx₀, by simp⟩
  have hy₀ : u x₀ ∈ O := hmaps hx₀D
  set J₀ := J (u x₀) with hJ₀def
  have hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E := hJ.2.2 _ hy₀
  have hLc : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E)) := hL _ hx₀D.1 (by simp)
  obtain ⟨Cf, hCf⟩ := JHolomorphic.eLpNorm_partials_le_halfPlane_of_hasCompactSupport p
    (by linarith) J₀ hJ₀ L hLc
  obtain ⟨CH, hCH⟩ := JHolomorphic.enorm_le_halfPlane_of_tsupport_subset_ball (E := E) p hp
  set Cf' := max Cf 0 with hCf'def
  set CH' := max CH 0 with hCH'def
  have hCf'0 : 0 ≤ Cf' := le_max_right _ _
  have hCH'0 : 0 ≤ CH' := le_max_right _ _
  -- Lipschitz bound and continuity of `J` near `u x₀`
  have hJd : ContDiffAt ℝ 1 J (u x₀) :=
    (hJ.2.1.contDiffAt (hJ.1.mem_nhds hy₀)).of_le (by exact_mod_cast le_top)
  obtain ⟨K, t, ht, hK⟩ := hJd.exists_lipschitzOnWith
  obtain ⟨η₁, hη₁, hη₁t⟩ := Metric.mem_nhds_iff.1 ht
  set ε : ℝ := 1 / (4 * (Cf' + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨η₂, hη₂, hη₂J⟩ := Metric.continuousAt_iff.1 hJd.continuousAt ε hε
  obtain ⟨R₁, hR₁, hR₁u⟩ :=
    Metric.continuousWithinAt_iff.1 (hc _ hx₀D) (min η₁ η₂) (lt_min hη₁ hη₂)
  set R₀ := min R₁ (ρ - |x₀|) with hR₀def
  have hR₀ : 0 < R₀ := lt_min hR₁ (by linarith)
  have hball : ∀ z ∈ ball (x₀ : ℂ) R₀, ‖z‖ < ρ := by
    intro z hz
    have h1 : dist z x₀ < ρ - |x₀| := lt_of_lt_of_le (mem_ball.1 hz) (min_le_right _ _)
    have h2 : ‖z‖ ≤ dist z x₀ + ‖((x₀ : ℝ) : ℂ)‖ := by
      rw [dist_eq_norm]
      calc ‖z‖ = ‖(z - x₀) + (x₀ : ℂ)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [hx₀n] at h2
    linarith
  have hnear : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, dist (u z) (u x₀) < min η₁ η₂ :=
    fun z hz => hR₁u ⟨hball z hz.1, hz.2⟩
      (lt_of_lt_of_le (mem_ball.1 hz.1) (min_le_left _ _))
  have hJε : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, ‖J (u z) - J₀‖ ≤ ε := by
    intro z hz
    have := hη₂J (lt_of_lt_of_le (hnear z hz) (min_le_right _ _))
    rw [dist_eq_norm] at this
    exact this.le
  have hJΛ : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im},
      ∀ z' ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im},
        ‖J (u z) - J (u z')‖ ≤ (K : ℝ) * ‖u z - u z'‖ := by
    intro z hz z' hz'
    have h1 : u z ∈ t := hη₁t (mem_ball.2 (lt_of_lt_of_le (hnear z hz) (min_le_left _ _)))
    have h2 : u z' ∈ t := hη₁t (mem_ball.2 (lt_of_lt_of_le (hnear z' hz') (min_le_left _ _)))
    have := hK.dist_le_mul (u z) h1 (u z') h2
    rwa [dist_eq_norm, dist_eq_norm] at this
  -- the region `V ⊆ D₀`
  have hVD : ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im} ⊆ {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} :=
    fun z hz => ⟨hball z hz.1, hz.2⟩
  have hmono : volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im}) ≤
      volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} := Measure.restrict_mono hVD le_rfl
  have hLpV : MemLp (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})) :=
    ⟨(measurable_fderiv ℝ u).aestronglyMeasurable,
      lt_of_le_of_lt (eLpNorm_mono_measure _ hmono) hLp⟩
  set A := (eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
    (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})).toReal with hAdef
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hA : eLpNorm (fun z => fderiv ℝ u z Complex.I) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal A := by
    rw [hAdef, ENNReal.ofReal_toReal hLp.ne]
    calc _ ≤ eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})) :=
          eLpNorm_mono fun z => by
            simpa using (fderiv ℝ u z).le_opNorm Complex.I
      _ ≤ _ := eLpNorm_mono_measure _ hmono
  -- choice of the radius
  set s : ℝ := 1 - 2 / p with hsdef
  have hs0 : 0 < s := by
    have : 2 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  set a : ℝ := Cf' * K * CH' * A with hadef
  have ha0 : 0 ≤ a := by positivity
  set b : ℝ := 1 / (4 * a + 4) with hbdef
  have hb0 : 0 < b := by positivity
  set r : ℝ := min (R₀ / 3) (b ^ s⁻¹ / 2) with hrdef
  have hr : 0 < r := lt_min (by linarith) (by have := Real.rpow_pos_of_pos hb0 s⁻¹; linarith)
  have h3r : 3 * r ≤ R₀ := by
    have := min_le_left (R₀ / 3) (b ^ s⁻¹ / 2); linarith
  have h2r : (2 * r) ^ s ≤ b := by
    have h1 : 2 * r ≤ b ^ s⁻¹ := by
      have := min_le_right (R₀ / 3) (b ^ s⁻¹ / 2); linarith
    calc (2 * r) ^ s ≤ (b ^ s⁻¹) ^ s := Real.rpow_le_rpow (by linarith) h1 hs0.le
      _ = b := Real.rpow_inv_rpow hb0.le hs0.ne'
  have h2r0 : 0 ≤ (2 * r) ^ s := Real.rpow_nonneg (by linarith) _
  set CM : ℝ := CH' * (2 * r) ^ s with hCMdef
  have hsm2 : Cf' * K * CM * A ≤ 1 / 4 := by
    have e1 : Cf' * K * CM * A = a * (2 * r) ^ s := by rw [hCMdef, hadef]; ring
    rw [e1]
    calc a * (2 * r) ^ s ≤ a * b := mul_le_mul_of_nonneg_left h2r ha0
      _ = a / (4 * a + 4) := by rw [hbdef]; ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsm1 : Cf' * ε ≤ 1 / 4 := by
    rw [hεdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hCf' : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal Cf' * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) :=
    fun ξ h1 h2 h3 h4 h5 h6 => (hCf ξ h1 h2 h3 h4 h5 h6).trans
      (by gcongr; exact le_max_left _ _)
  have hCM : ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (x₀ : ℂ) (2 * r) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal CM *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})) :=
    fun ξ h1 h2 h3 h4 h5 z hz => (hCH x₀ (2 * r) (by linarith) ξ h1 h2 h3 h4 h5 z hz).trans
      (by
        gcongr ?_ * _
        exact ENNReal.ofReal_le_ofReal
          (by rw [hCMdef]; exact mul_le_mul_of_nonneg_right (le_max_left CH 0) h2r0))
  obtain ⟨C, hC⟩ := exists_eLpNorm_diffQuot_partials_halfBall_le_of_add_eq_zero p hp J L x₀ R₀ r
    hr h3r u (hc.mono fun z hz => ⟨hball z hz.1, hz.2⟩)
    ((hs.of_le (by exact_mod_cast le_top)).mono hVD)
    (fun z hz => (hhol z (hVD hz)).2)
    (fun x hx => hbdry x (hball _ hx) (by simp))
    hLpV J₀ Cf' CM K ε A K.2 hε.le hCf' hCM hJε hJΛ hA hsm1 hsm2
  exact ⟨r, hr, C, hC⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

theorem solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (L : Submodule ℝ E) (ρ : ℝ) (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (x₀ : ℝ) (hx₀ : |x₀| < ρ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) 1 - fderiv ℝ u z 1)) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) +
        eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) Complex.I - fderiv ℝ u z Complex.I))
          (ENNReal.ofReal p) (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) ≤
        ENNReal.ofReal C :=
  FiniteEnergyPlane.exists_eLpNorm_diffQuot_fderiv_halfBall_le_of_isJHolomorphicOn_glue p hp J O hJ L ρ u hc hs hhol hmaps hbdry hL hLp x₀ hx₀
