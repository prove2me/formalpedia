-- Prove2me | solution 1 for PositivityTheory.Xgn.NoPoleDisc.line_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:32:28.912469+00:00
-- url     : https://prove2.me/submissions/248a6049-89b4-4eca-9147-d3f08d3c82cb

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
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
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
theorem _root_.solution {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) (hQ : Q ≠ 0) (c : Fin d → ℂ) :
    ∃ v : Fin d → ℂ, ∀ᶠ t : ℂ in 𝓝[≠] 0, MvPolynomial.eval (c + t • v) Q ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x)
  refine ⟨w - c, ?_⟩
  let R : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (c i) + Polynomial.X * Polynomial.C ((w - c) i)) Q
  have hR : ∀ t, R.eval t = MvPolynomial.eval (c + t • (w - c)) Q := fun t => by
    rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
    show ((Polynomial.aeval t).comp (MvPolynomial.aeval _)) Q = _
    congr 1
    ext i
    simp
  have h0 : R ≠ 0 := fun h => hw (by simpa [h] using (hR 1).symm)
  have := (Polynomial.finite_setOfPred_isRoot h0).eventually_cofinite_notMem
  filter_upwards [nhdsNE_le_cofinite (0 : ℂ) this] with t ht
  rw [← hR]
  exact ht
end PositivityTheory.Xgn.NoPoleDisc
