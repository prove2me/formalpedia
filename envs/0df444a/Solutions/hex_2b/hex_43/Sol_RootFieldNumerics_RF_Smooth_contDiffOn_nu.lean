-- Prove2me | solution 1 for RootFieldNumerics.RF.Smooth.contDiffOn_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:39:09.360462+00:00
-- url     : https://prove2.me/submissions/279abb7e-4d4e-440a-b293-183697d11561

import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_50.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariantStatement
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_ba.hex_ba.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsUnitMetric
import Theorems.hex_81.hex_40.Thm_RootFieldNumerics_RF_Smooth_contDiff_evC
import Theorems.hex_30.hex_ab.Thm_RootFieldNumerics_RF_Smooth_blk_pos
import Theorems.hex_02.hex_fe.Thm_RootFieldNumerics_RF_Smooth_contDiff_blk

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
theorem _root_.solution (f : MRing J) (d : K → ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (nu f d) {w | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w : (Σ k, J k) → ℂ => ‖evC w f‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_evC f)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w : (Σ k, J k) → ℂ => ∏ k, blk k w ^ d k :=
    contDiff_prod fun k _ => (contDiff_blk k).pow _
  exact h1.contDiffOn.div h2.contDiffOn fun w hw =>
    (Finset.prod_pos fun k _ => pow_pos (blk_pos hw k) _).ne'
end RootFieldNumerics.RF.Smooth
