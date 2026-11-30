-- Prove2me | solution 1 for helmholtz_L2_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:03:29.239129+00:00
-- url     : https://prove2.me/submissions/8263d7e0-5595-4b73-9856-5ffe766d0842

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_ce.hex_52.Thm_runge_core
public import Theorems.hex_40.hex_95.Thm_contDiff_rungeBumpC
public import Theorems.hex_2c.hex_5e.Thm_hasCompactSupport_rungeBumpC
public import Theorems.hex_dd.hex_ce.Thm_exists_rungeBump_ne_zero
public import Theorems.hex_04.hex_22.Thm_fourier_eq_integral_planeWave
public import Theorems.hex_6d.hex_73.Thm_contDiff_planeWave
public import Theorems.hex_7e.hex_9f.Thm_isHelmholtzOn_planeWave
public import Theorems.hex_96.hex_ac.Thm_isCompact_cthickening_of_isBounded
public import Theorems.hex_ef.hex_5d.Thm_convolution_rungeBump_eq_zero
public import Theorems.hex_3e.hex_0e.Thm_integral_convolution_mul_helmholtz
public import Theorems.hex_0c.hex_13.Thm_isHelmholtzOn_zero
public import Theorems.hex_6a.hex_60.Thm_IsHelmholtzOn_const_smul
public import Theorems.hex_2d.hex_d4.Thm_L2_norm_sq_toLp
public import Theorems.hex_46.hex_1e.Thm_L2_inner_toLp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : 0 < k) {Ω A B : Set ℂ} (hΩ : IsOpen Ω)
    (hA : IsCompact A) (hAΩ : A ⊆ Ω) (hAc : IsPreconnected Aᶜ) (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {δ : ℝ} (hδ : 0 < δ) (hBA : cthickening δ B ⊆ A)
    {φ : ℂ → ℂ} (hφ : IsHelmholtzOn k φ Ω) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℂ → ℂ, IsHelmholtzOn k ψ univ ∧ ∫ z in B, ‖ψ z - φ z‖ ^ 2 < η := by
  set μ := volume.restrict B with hμdef
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hBb.measure_lt_top.ne
  set K := cthickening δ B with hKdef
  have hK : IsCompact K := isCompact_cthickening_of_isBounded hBb δ
  have hKm : MeasurableSet K := isClosed_cthickening.measurableSet
  have hBK : B ⊆ K := self_subset_cthickening B
  have hKΩ : K ⊆ Ω := hBA.trans hAΩ
  have hmem : ∀ f : ℂ → ℂ, ContinuousOn f K → MemLp f 2 μ := fun f hf => by
    have : MemLp f 2 (volume.restrict K) :=
      (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable hKm)).2
        (ContinuousOn.integrableOn_compact hK (hf.norm.pow 2))
    exact this.mono_measure (Measure.restrict_mono hBK le_rfl)
  have hφK : ContinuousOn φ K := hφ.1.continuousOn.mono hKΩ
  set φL := (hmem φ hφK).toLp φ with hφLdef
  set S : Set (Lp ℂ 2 μ) :=
    {f | ∃ ψ : ℂ → ℂ, IsHelmholtzOn k ψ univ ∧ ∃ h : MemLp ψ 2 μ, f = h.toLp ψ} with hSdef
  set M := Submodule.span ℂ S with hMdef
  have hMS : ∀ m ∈ M, m ∈ S := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, isHelmholtzOn_zero k univ, MemLp.zero, (MemLp.toLp_zero _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨ψ1, h1, m1, rfl⟩ := hx
      obtain ⟨ψ2, h2, m2, rfl⟩ := hy
      exact ⟨ψ1 + ψ2, h1.add h2, m1.add m2, (MemLp.toLp_add m1 m2).symm⟩
    | smul c x _ hx =>
      obtain ⟨ψ1, h1, m1, rfl⟩ := hx
      exact ⟨c • ψ1, h1.const_smul c, m1.const_smul c, (MemLp.toLp_const_smul c m1).symm⟩
  -- the mean value constant
  obtain ⟨ρk, hρk, hne⟩ := exists_rungeBump_ne_zero k
  set ρ1 := min (δ / 2) ρk with hρ1def
  have hρ1 : 0 < ρ1 := lt_min (by linarith) hρk
  have hρδ : ρ1 < δ := (min_le_left _ _).trans_lt (by linarith)
  set c := ∫ t, (rungeBump ρ1 t : ℂ) * fbWave k 0 t with hcdef
  have hc : c ≠ 0 := hne ρ1 ⟨hρ1, min_le_right _ _⟩
  -- `φL` lies in the closure of `M`
  have hφcl : φL ∈ M.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
    intro g hg
    rw [Submodule.mem_orthogonal'] at hg
    set Fd : ℂ → ℂ := B.indicator fun x => conj (g x) with hFddef
    have hFdB : ∀ t ∉ B, Fd t = 0 := fun t ht => indicator_of_notMem ht _
    have hFdint : Integrable Fd := by
      rw [integrable_indicator_iff hB]
      exact (Complex.conjCLE.toContinuousLinearMap).integrable_comp
        ((Lp.memLp g).integrable one_le_two)
    have hpair : ∀ (f : ℂ → ℂ) (hf : MemLp f 2 μ), ⟪g, hf.toLp f⟫_ℂ = ∫ x, Fd x * f x := by
      intro f hf
      rw [L2_inner_toLp, ← integral_indicator hB]
      congr 1; funext x
      by_cases hx : x ∈ B <;> simp [hFddef, hx]
    have hzero : ∀ ψ : ℂ → ℂ, IsHelmholtzOn k ψ univ → ∀ h : MemLp ψ 2 μ,
        ∫ x, Fd x * ψ x = 0 := fun ψ hψ h => by
      rw [← hpair ψ h]
      exact hg _ (Submodule.subset_span ⟨ψ, hψ, h, rfl⟩)
    set G := Fd ⋆[ContinuousLinearMap.mul ℝ ℂ] fun t => (rungeBump ρ1 t : ℂ) with hGdef
    have hGs : ContDiff ℝ ∞ G :=
      (hasCompactSupport_rungeBumpC hρ1).contDiff_convolution_right
        (ContinuousLinearMap.mul ℝ ℂ) hFdint.locallyIntegrable (contDiff_rungeBumpC ρ1)
    have hGA : ∀ z ∉ A, G z = 0 := fun z hz =>
      convolution_rungeBump_eq_zero hρ1 hρδ.le hFdB (fun h => hz (hBA h))
    have hvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → 𝓕 G ξ = 0 := by
      intro ξ hξ
      rw [fourier_eq_integral_planeWave, integral_convolution_mul_helmholtz (Ω := univ) hk.ne'
        hρ1 hρδ hBb (subset_univ _) hFdint hFdB (isHelmholtzOn_planeWave hξ univ)]
      rw [hzero _ (isHelmholtzOn_planeWave hξ univ)
        (hmem _ (contDiff_planeWave ξ).continuous.continuousOn), mul_zero]
    have hcore := runge_core hk hΩ hA hAΩ hAc hGs hGA hvan hφ
    rw [integral_convolution_mul_helmholtz hk.ne' hρ1 hρδ hBb hKΩ hFdint hFdB hφ] at hcore
    rw [inner_eq_zero_symm, hpair]
    exact (mul_eq_zero.1 hcore).resolve_left hc
  have hφcl' : φL ∈ closure (M : Set (Lp ℂ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hφcl
  obtain ⟨m, hm, hdist⟩ := Metric.mem_closure_iff.1 hφcl' (Real.sqrt η) (Real.sqrt_pos.2 hη)
  obtain ⟨ψ, hψ, hψm, rfl⟩ := hMS m hm
  refine ⟨ψ, hψ, ?_⟩
  have hsub := (hmem φ hφK).sub hψm
  have e1 : ∫ z in B, ‖ψ z - φ z‖ ^ 2 = ‖hsub.toLp (φ - ψ)‖ ^ 2 := by
    rw [L2_norm_sq_toLp]
    congr 1; funext z
    rw [Pi.sub_apply, norm_sub_rev]
  rw [e1, MemLp.toLp_sub (hmem φ hφK) hψm, ← dist_eq_norm]
  have h0 : 0 ≤ dist φL (hψm.toLp ψ) := dist_nonneg
  calc dist φL (hψm.toLp ψ) ^ 2 < Real.sqrt η ^ 2 := by gcongr
    _ = η := Real.sq_sqrt hη.le
