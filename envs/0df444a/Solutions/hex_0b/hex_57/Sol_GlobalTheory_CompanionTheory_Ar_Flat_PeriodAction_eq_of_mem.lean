-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction.eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:59.600362+00:00
-- url     : https://prove2.me/submissions/48ef7b21-af54-4141-b95b-e10147eafe61

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_24.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsModuleStructure
import Theorems.hex_5a.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PeriodAction_P_injective
import Theorems.hex_23.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PeriodAction_eventually_eq
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_36.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Regular_convex_logCover_7e1cb67a0f5e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction
open GroundTheory.Heights₂.Heights.Regular
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction
theorem _root_.solution (A : (Fin n → ℂ) → Module.End ℂ (Fin g → ℂ))
    (hA : ∀ x, DifferentiableOn ℂ (fun z => A z x) (Metric.ball 0 1))
    (hex : ∀ w ∈ logCover L.a_le, ∀ x, ∃ y, L.P w y = A (expCover a w) (L.P w x))
    (x y : Λ) {w₀ w₁ : Fin n → ℂ} (h0 : w₀ ∈ logCover L.a_le) (h1 : w₁ ∈ logCover L.a_le)
    (h : L.P w₀ y = A (expCover a w₀) (L.P w₀ x)) :
    L.P w₁ y = A (expCover a w₁) (L.P w₁ x) := by
  classical
  choose φ hφ using fun w : logCover L.a_le => hex w.1 w.2 x
  have hlc : IsLocallyConstant φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w
    have h2 := (continuous_subtype_val.continuousAt (x := w)).eventually
      (eventually_eq L A hA hex x (φ w) w.2 (hφ w))
    filter_upwards [h2] with w' hw'
    exact P_injective L w'.2 ((hφ w').trans hw'.symm)
  haveI : PreconnectedSpace (logCover L.a_le) :=
    Subtype.preconnectedSpace (convex_logCover L.a_le).isPreconnected
  have h2 := hlc.apply_eq_of_preconnectedSpace ⟨w₀, h0⟩ ⟨w₁, h1⟩
  have hy : φ ⟨w₀, h0⟩ = y := P_injective L h0 ((hφ ⟨w₀, h0⟩).trans h.symm)
  rw [← hy, h2]
  exact hφ ⟨w₁, h1⟩
end GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction
