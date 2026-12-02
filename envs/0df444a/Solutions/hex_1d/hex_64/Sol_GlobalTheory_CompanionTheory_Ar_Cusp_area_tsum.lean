-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.area_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:17:24.90743+00:00
-- url     : https://prove2.me/submissions/61d54d8e-7820-4767-b143-95fd845e974e

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOnNhdOfDifferentiableOn
import Definitions.hex_03.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariables
import Definitions.hex_50.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SheetCoverOfArithmeticVariety
import Theorems.hex_b5.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_norm_fibSum_le
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_59.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_Geo_area_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution {n : ℕ} (O : ℕ → Set (Fin n → ℂ)) (Q : ℕ → (Fin n → ℂ) → Fin n → ℂ)
    (h : ℕ → (Fin n → ℂ) → ℝ) (hO : ∀ m, IsOpen (O m))
    (hQ : ∀ m, ∀ u ∈ O m, AnalyticAt ℂ (Q m) u ∧
      LinearMap.det (fderiv ℂ (Q m) u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ≠ 0)
    (hh : ∀ m, IntegrableOn (h m) (O m)) (hfin : ∀ m y, (O m ∩ Q m ⁻¹' {y}).Finite)
    (hs : Summable fun m => ∫ u in O m, |h m u|) :
    ∫ y, ∑' m, fibSum (O m) (Q m) (h m) y = ∑' m, ∫ u in O m, h m u := by
  have hA := fun m => area_open (hO m) (hQ m) (hh m) (ae_of_all _ (hfin m))
  have hA' := fun m => area_open (hO m) (hQ m) (h := fun u => |h m u|) (hh m).abs (ae_of_all _ (hfin m))
  have hsn : Summable fun m => ∫ y, ‖fibSum (O m) (Q m) (h m) y‖ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) hs
    rw [(hA' m).2]
    exact integral_mono (hA m).1.norm (hA' m).1 fun y => norm_fibSum_le (hfin m y)
  rw [← integral_tsum_of_summable_integral_norm (fun m => (hA m).1) hsn]
  exact tsum_congr fun m => ((hA m).2).symm
end GlobalTheory.CompanionTheory.Ar.Cusp
