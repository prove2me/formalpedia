-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_eval_map_rename__149aa69228a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:04:36.300402+00:00
-- url     : https://prove2.me/submissions/6f60e3a9-32b9-4657-8a41-cfdd51bcab35

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_31.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullbackStatement
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_d1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsGoodStatementStatement
import Definitions.hex_a3.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexedStatement
import Definitions.hex_5b.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelationStatement
import Definitions.hex_db.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitRootAnalyticStatement
import Definitions.hex_83.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogRelationRatioReindexStatement
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open MvPolynomial GroundTheory.Heights₂.Heights.Inter
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
theorem _root_.solution (zt : (Σ k, J k) → ℂ) (v : (Σ k, J₀ k) → (Σ k, J k)) (s : MRing J₀) :
    eval zt (map (Int.castRingHom ℂ) (rename v s : MRing J)) = eval (fun p => zt (v p)) (map (Int.castRingHom ℂ) s) := by
  rw [map_rename, eval_rename]
  rfl
end GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
