-- Prove2me | solution 1 for RootFieldNumerics.Ref.Flat.mem_ptsOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:47:15.032727+00:00
-- url     : https://prove2.me/submissions/e716f237-88eb-44c3-90e6-3f22ed27b74c

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_47.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermLineOfLocalSmooth
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
import Definitions.hex_d7.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ValNeOfIntegral
import Theorems.hex_df.hex_3d.Thm_RootFieldNumerics_Ref_Flat_aeval_eq_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open RootFieldNumerics.Ref.Flat
open GlobalTheory.CompanionTheory.Ar.LocVal
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace RootFieldNumerics.Ref.Flat
theorem _root_.solution {P : Ideal (MRing ι)} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) : z ∈ Small.ptsOver ℂ P :=
  ⟨hz.1, fun f hf => by rw [aeval_eq_eval]; exact hz.2 f hf⟩
end RootFieldNumerics.Ref.Flat
