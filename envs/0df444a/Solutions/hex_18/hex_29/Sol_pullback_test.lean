-- Prove2me | solution 1 for pullback_test
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:33.414163+00:00
-- url     : https://prove2.me/submissions/179a7aaf-d021-480a-975b-f3c7137af95b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
public import Theorems.hex_18.hex_d4.Thm_pullbackLin_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {Ω Ω' : Set ℂ} {Φ Ψ : ℂ → ℂ}
theorem _root_.solution (hΩ : IsOpen Ω) (hΦ : DifferentiableOn ℂ Φ Ω) (hΨ : ContinuousOn Ψ Ω')
    (hΨmaps : MapsTo Ψ Ω' Ω) (hΨΦ : ∀ z ∈ Ω, Φ z ∈ Ω' ∧ Ψ (Φ z) = z) {u : ℂ → ℝ}
    (hu : u ∈ testFunctions Ω') :
    pullbackLin Ω Φ u ∈ testFunctions Ω ∧
      ∀ z, z ∉ Ω → Ω.indicator (fun z => u (Φ z)) =ᶠ[𝓝 z] 0 := by
  obtain ⟨hu, hus, husub⟩ := hu
  set K := tsupport u with hK
  have hKc : IsCompact K := hus
  have hK'c : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (hΨ.mono husub)
  have hK'Ω : Ψ '' K ⊆ Ω := by rintro _ ⟨w, hw, rfl⟩; exact hΨmaps (husub hw)
  have hΦsmooth : ∀ z ∈ Ω, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ z := fun z hz =>
    ((hΦ.contDiffOn hΩ (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt (hΩ.mem_nhds hz)).restrict_scalars ℝ
  have hsupp : ∀ z, pullbackLin Ω Φ u z ≠ 0 → z ∈ Ψ '' K := by
    intro z hz
    rw [pullbackLin_apply] at hz
    by_cases hzΩ : z ∈ Ω
    · rw [Set.indicator_of_mem hzΩ] at hz
      exact ⟨Φ z, subset_tsupport _ hz, (hΨΦ z hzΩ).2⟩
    · rw [Set.indicator_of_notMem hzΩ] at hz; exact absurd rfl hz
  have hzero : ∀ z, z ∉ Ψ '' K → pullbackLin Ω Φ u =ᶠ[𝓝 z] 0 := by
    intro z hz
    filter_upwards [hK'c.isClosed.isOpen_compl.mem_nhds hz] with y hy
    by_contra h
    exact hy (hsupp y h)
  refine ⟨⟨?_, HasCompactSupport.intro hK'c fun z hz => by_contra fun h => hz (hsupp z h),
    (closure_minimal (fun z hz => hsupp z hz) hK'c.isClosed).trans hK'Ω⟩,
    fun z hz => hzero z fun h => hz (hK'Ω h)⟩
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hzΩ : z ∈ Ω
  · have heq : (fun y => u (Φ y)) =ᶠ[𝓝 z] pullbackLin Ω Φ u := by
      filter_upwards [hΩ.mem_nhds hzΩ] with y hy
      rw [pullbackLin_apply, Set.indicator_of_mem hy]
    exact ((hu.contDiffAt).comp z (hΦsmooth z hzΩ)).congr_of_eventuallyEq heq.symm
  · have hz' : z ∉ Ψ '' K := fun h => hzΩ (hK'Ω h)
    exact contDiffAt_const.congr_of_eventuallyEq (hzero z hz')
