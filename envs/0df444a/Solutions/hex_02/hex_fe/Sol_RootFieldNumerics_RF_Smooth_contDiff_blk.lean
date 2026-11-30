-- Prove2me | solution 1 for RootFieldNumerics.RF.Smooth.contDiff_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:26:38.935063+00:00
-- url     : https://prove2.me/submissions/c18ba979-33a6-4b2d-967a-6d18b07f01cc

import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_50.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariantStatement
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_ba.hex_ba.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsUnitMetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
open RootFieldNumerics RootFieldNumerics.RF RootFieldNumerics.RF.Smooth
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace RootFieldNumerics.RF.Smooth
theorem _root_.solution (k : K) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (blk (J := J) k) := by
  unfold blk
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ (⟨k, i⟩ : Σ k, J k))
end RootFieldNumerics.RF.Smooth
