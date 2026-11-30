-- Prove2me | solution 1 for integral_convolution_mul_helmholtz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:51:54.273828+00:00
-- url     : https://prove2.me/submissions/25970989-0ca6-4f93-b9c3-45b01c689697

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1f.hex_a9.Thm_integral_radial_mul_helmholtz
public import Theorems.hex_f1.hex_63.Thm_continuous_rungeBump0
public import Theorems.hex_d1.hex_31.Thm_rungeBump0_eq_zero
public import Theorems.hex_40.hex_95.Thm_contDiff_rungeBumpC
public import Theorems.hex_2c.hex_5e.Thm_hasCompactSupport_rungeBumpC
public import Theorems.hex_96.hex_ac.Thm_isCompact_cthickening_of_isBounded
public import Theorems.hex_ef.hex_5d.Thm_convolution_rungeBump_eq_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : k ≠ 0) {Ω B : Set ℂ} {δ ρ1 : ℝ}
    (hρ1 : 0 < ρ1) (hρδ : ρ1 < δ) (hBb : Bornology.IsBounded B)
    (hBΩ : cthickening δ B ⊆ Ω) {F : ℂ → ℂ} (hF : Integrable F) (hFB : ∀ t ∉ B, F t = 0)
    {u : ℂ → ℂ} (hu : IsHelmholtzOn k u Ω) :
    ∫ z, (F ⋆[ContinuousLinearMap.mul ℝ ℂ] fun t => (rungeBump ρ1 t : ℂ)) z * u z =
      (∫ t, (rungeBump ρ1 t : ℂ) * fbWave k 0 t) * ∫ t, F t * u t := by
  set χ : ℂ → ℂ := fun t => (rungeBump ρ1 t : ℂ) with hχdef
  set K := cthickening δ B with hKdef
  have hK : IsCompact K := isCompact_cthickening_of_isBounded hBb δ
  have hKm : MeasurableSet K := isClosed_cthickening.measurableSet
  have hucK : ContinuousOn u K := hu.1.continuousOn.mono hBΩ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hucK
  set ū := K.indicator u with hūdef
  have hūM : ∀ z, ‖ū z‖ ≤ max M 0 := fun z => by
    by_cases hz : z ∈ K
    · simp only [hūdef, indicator_of_mem hz]; exact (hM z hz).trans (le_max_left _ _)
    · simp [hūdef, indicator_of_notMem hz]
  have hūm : AEStronglyMeasurable ū volume :=
    (aestronglyMeasurable_indicator_iff hKm).2 (hucK.aestronglyMeasurable hKm)
  have hχint : Integrable χ :=
    (contDiff_rungeBumpC ρ1 (n := 0)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_rungeBumpC hρ1)
  -- step a: replace `u` by its truncation
  have stepa : ∫ z, (F ⋆[ContinuousLinearMap.mul ℝ ℂ] χ) z * u z =
      ∫ z, (F ⋆[ContinuousLinearMap.mul ℝ ℂ] χ) z * ū z := by
    congr 1; funext z
    by_cases hz : z ∈ K
    · simp [hūdef, indicator_of_mem hz]
    · rw [convolution_rungeBump_eq_zero hρ1 hρδ.le hFB hz]; simp
  -- step b, c: Fubini
  have hint : Integrable (Function.uncurry fun z t => F t * χ (z - t) * ū z)
      (volume.prod volume) := by
    have h1 := hF.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hχint
      (μ := volume) (ν := volume)
    have h2 := h1.bdd_mul (f := fun p : ℂ × ℂ => ū p.1) (c := max M 0)
      hūm.comp_fst (Eventually.of_forall fun p => hūM p.1)
    refine h2.congr (Eventually.of_forall fun p => ?_)
    simp only [ContinuousLinearMap.mul_apply', Function.uncurry]
    ring
  have stepb : ∫ z, (F ⋆[ContinuousLinearMap.mul ℝ ℂ] χ) z * ū z =
      ∫ z, ∫ t, F t * χ (z - t) * ū z := by
    congr 1; funext z
    rw [convolution_def, ← integral_mul_const]
    rfl
  rw [stepa, stepb, integral_integral_swap hint, ← integral_const_mul]
  congr 1; funext t
  by_cases ht : t ∈ B
  · have hball : ball t δ ⊆ K := fun y hy =>
      mem_cthickening_of_dist_le y t δ B ht (mem_ball.1 hy).le
    have e1 : ∫ z, F t * χ (z - t) * ū z = F t * ∫ z, χ (z - t) * ū z := by
      rw [← integral_const_mul]; congr 1; funext z; ring
    have e2 : ∫ z, χ (z - t) * ū z = ∫ s, (rungeBump0 ρ1 ‖s‖ : ℂ) * u (t + s) := by
      rw [← integral_add_left_eq_self (fun z => χ (z - t) * ū z) t]
      congr 1; funext s
      simp only [add_sub_cancel_left, hχdef]
      by_cases hs : ‖s‖ < ρ1
      · have hmem : t + s ∈ K := hball (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
        simp [hūdef, indicator_of_mem hmem, rungeBump]
      · simp [rungeBump, rungeBump0_eq_zero hρ1 (not_lt.1 hs)]
    rw [e1, e2, integral_radial_mul_helmholtz hk (hu.mono (hball.trans hBΩ))
      (continuous_rungeBump0 ρ1) hρδ (fun r hr => rungeBump0_eq_zero hρ1 hr)]
    simp only [rungeBump]
    ring
  · simp [hFB t ht]
