-- Prove2me | solution 1 for PositivityTheory.Xgn.NoPoleDisc.disc_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:17.607398+00:00
-- url     : https://prove2.me/submissions/15fb8859-fc95-48ab-876c-4a642a7ee9ef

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
import Theorems.hex_d9.hex_3d.Thm_PositivityTheory_Xgn_NoPoleDisc_exists_point
import Theorems.hex_0c.hex_ab.Thm_PositivityTheory_Xgn_NoPoleDisc_disc_smooth
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_41.hex_a4.Thm_ReciprocityTheory_CA_DepthGE_of_ringEquiv
import Theorems.hex_2c.hex_d9.Thm_ReciprocityTheory_CA_IsCM_of_ringEquiv
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution {K A S : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing S] [IsRegularLocalRing S] [Algebra A S] (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime S p]
    (σ : K →+* ℂ) {c a b : A} (hc : c ≠ 0) (ha : a ∈ p) (hb : b ∉ p) :
    ∃ (ψ : (Fin 1 → ℂ) → (A →+* ℂ)) (C : ℝ), IsHolPts (ball 0 1) ψ ∧
      (∀ z ∈ ball (0 : Fin 1 → ℂ) 1, (ψ z).comp (algebraMap K A) = σ) ∧
      ∀ z ∈ punct 1 1 1, ψ z c ≠ 0 ∧ ψ z b ≠ 0 ∧ ‖ψ z a / ψ z b‖ ≤ C * ‖z 0‖ := by
  have : CharZero K := σ.charZero
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv p.primeCompl S (Localization.AtPrime p)).toRingEquiv
  have : Algebra.IsSmoothAt K p := GlobalTheory.formallySmooth_of_isRegularLocalRing_of_perfectField K _
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨g, hg, ⟨_, _, _, _, ⟨P⟩⟩⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K p
  have : Algebra.IsStandardSmoothOfRelativeDimension P.dimension K (Localization.Away g) := ⟨_, _, _, ‹_›, P, rfl⟩
  have g0 : g ≠ 0 := fun h => hg (h ▸ p.zero_mem)
  have hle : Submonoid.powers g ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors g0
  have : IsDomain (Localization.Away g) := IsLocalization.isDomain_localization hle
  obtain ⟨χ, h1, h2, h3⟩ := exists_point σ p (Ideal.IsPrime.mul_notMem ‹_› hb hg)
  rw [map_mul] at h3
  let ψ₀ : Localization.Away g →+* ℂ := IsLocalization.Away.lift g (g := χ) (right_ne_zero_of_mul h3).isUnit
  have hψ : ∀ x, ψ₀ (algebraMap A _ x) = χ x := IsLocalization.Away.lift_eq g _
  obtain ⟨ψ, C, b₁, b₂, b₃⟩ := disc_smooth P.dimension σ ψ₀
    (by rw [← h1]; ext k; simp [IsScalarTower.algebraMap_apply K A (Localization.Away g), hψ])
    (c := algebraMap A _ c) (a := algebraMap A _ a) (b := algebraMap A _ b)
    (fun h => hc (IsLocalization.injective _ hle (h.trans (map_zero _).symm))) (by rw [hψ, h2 a ha])
    (by rw [hψ]; exact left_ne_zero_of_mul h3)
  refine ⟨fun z => (ψ z).comp (algebraMap A _), C, ⟨isOpen_ball, fun x => b₁.2 _⟩, fun z hz => ?_, b₃⟩
  rw [← b₂ z hz, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
end PositivityTheory.Xgn.NoPoleDisc
