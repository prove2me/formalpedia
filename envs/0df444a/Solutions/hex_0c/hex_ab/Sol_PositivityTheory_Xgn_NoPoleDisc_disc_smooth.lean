-- Prove2me | solution 1 for PositivityTheory.Xgn.NoPoleDisc.disc_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:35.837166+00:00
-- url     : https://prove2.me/submissions/9fc5c7fb-ea19-4edf-89c1-4fc3afba70bb

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_d9.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueLocallyRegularFunction
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisAlt
import Definitions.hex_bd.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicDiscAvoidingPole
import Theorems.hex_7c.hex_a1.Thm_PositivityTheory_Xgn_NoPoleDisc_exists_dvd
import Theorems.hex_de.hex_3f.Thm_PositivityTheory_Xgn_NoPoleDisc_der_zero_etale
import Theorems.hex_23.hex_28.Thm_PositivityTheory_Xgn_NoPoleDisc_line_ne
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a4.hex_c7.Thm_PositivityTheory_Xgn_HolomorphicChart_chart_alt_bis
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.NoPoleDisc
open PositivityTheory.Xgn.HolomorphicChart
namespace PositivityTheory.Xgn.NoPoleDisc
theorem _root_.solution {K B : Type} [Field K] [CommRing B] [IsDomain B] [Algebra K B] (d : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension d K B] (σ : K →+* ℂ) (ψ₀ : B →+* ℂ)
    (h₀ : ψ₀.comp (algebraMap K B) = σ) {c a b : B} (hc : c ≠ 0) (ha : ψ₀ a = 0) (hb : ψ₀ b ≠ 0) :
    ∃ (ψ : (Fin 1 → ℂ) → (B →+* ℂ)) (C : ℝ), IsHolPts (ball 0 1) ψ ∧
      (∀ z ∈ ball (0 : Fin 1 → ℂ) 1, (ψ z).comp (algebraMap K B) = σ) ∧
      ∀ z ∈ punct 1 1 1, ψ z c ≠ 0 ∧ ψ z b ≠ 0 ∧ ‖ψ z a / ψ z b‖ ≤ C * ‖z 0‖ := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial d K B
  let := g.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin d) K) B := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have : Algebra.Etale (MvPolynomial (Fin d) K) B := hg
  obtain ⟨q, hq, e, he⟩ := exists_dvd (P := MvPolynomial (Fin d) K) hc
  obtain ⟨O, Φ, oO, mO, a₁, a₂, a₃⟩ := chart_alt_bis d σ ψ₀ h₀ (fun i => algebraMap _ B (MvPolynomial.X (R := K) i))
    (fun δ h1 h2 h3 => der_zero_etale ψ₀ δ h1 h2 h3)
  set c₀ : Fin d → ℂ := fun i => ψ₀ (algebraMap _ B (MvPolynomial.X (R := K) i)) with hc₀
  have e₀ : Φ c₀ = ψ₀ := by
    simpa using a₃ (pure ()) (fun _ => ψ₀) (fun _ => tendsto_const_nhds) (by simpa using h₀)
  obtain ⟨v, hv⟩ := line_ne (MvPolynomial.map σ q)
    (fun h => hq (MvPolynomial.map_injective σ σ.injective (by simpa using h))) c₀
  have ev : ∀ u ∈ O, Φ u (algebraMap _ B q) = MvPolynomial.eval u (MvPolynomial.map σ q) := fun u hu => by
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom]
    show ((Φ u).comp (algebraMap _ B)) q = _
    congr 1
    ext k
    · rw [← (a₁ u hu).1]
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    · simpa using (a₁ u hu).2 k
  let L : ℂ → (Fin d → ℂ) := fun t => c₀ + t • v
  have dL : Differentiable ℂ L := by fun_prop
  have L0 : L 0 = c₀ := by simp [L]
  have nO : O ∈ 𝓝 (L 0) := L0 ▸ oO.mem_nhds mO
  have dΦ : ∀ x, DifferentiableAt ℂ (fun t => Φ (L t) x) 0 := fun x =>
    ((a₂ x).differentiableAt nO).comp 0 (dL 0)
  have b0 : Φ (L 0) b ≠ 0 := by rwa [L0, e₀]
  obtain ⟨C, hC⟩ := ((dΦ a).div (dΦ b) b0).isBigO_sub.bound
  have t₁ : ∀ᶠ t in 𝓝 (0 : ℂ), L t ∈ O := (dL 0).continuousAt.preimage_mem_nhds nO
  have t₂ := (dΦ b).continuousAt.eventually_ne b0
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (t₁.and (t₂.and (hC.and (eventually_nhdsWithin_iff.1 hv))))
  have εC : (ε : ℂ) ≠ 0 := by exact_mod_cast ε0.ne'
  have nε : ∀ z : Fin 1 → ℂ, ‖(ε : ℂ) * z 0‖ = ε * ‖z 0‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ε0.le]
  have mε : ∀ z ∈ ball (0 : Fin 1 → ℂ) 1, (ε : ℂ) * z 0 ∈ ball (0 : ℂ) ε := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [nε]
    exact mul_lt_of_lt_one_right ε0 ((norm_le_pi_norm z 0).trans_lt hz)
  refine ⟨fun z => Φ (L (ε * z 0)), C * ε, ⟨isOpen_ball, fun x => ?_⟩, fun z hz => (a₁ _ (hε (mε z hz)).1).1,
    fun z hz => ?_⟩
  · exact (a₂ x).comp (f := fun z : Fin 1 → ℂ => L (ε * z 0)) (by fun_prop) fun z hz => (hε (mε z hz)).1
  · obtain ⟨h1, h2, h3, h4⟩ := hε (mε z hz.1)
    refine ⟨fun h => h4 (mul_ne_zero εC (hz.2 0 one_pos)) ?_, h2, ?_⟩
    · rw [← ev _ h1, he, map_mul, h, zero_mul]
    · simpa [L0, e₀, ha, abs_of_pos ε0, _root_.mul_assoc] using h3
end PositivityTheory.Xgn.NoPoleDisc
