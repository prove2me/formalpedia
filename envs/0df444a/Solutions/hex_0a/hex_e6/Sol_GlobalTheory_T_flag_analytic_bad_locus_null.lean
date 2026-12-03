-- Prove2me | solution 1 for GlobalTheory.T.flag_analytic_bad_locus_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T04:02:39.718023+00:00
-- url     : https://prove2.me/submissions/a0561407-121a-4606-8701-b9f22d6d2644

import Mathlib
import Definitions.hex_4d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticBadLocusNull
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_15.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticBadLocusNullStatement
import Theorems.hex_ba.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_null_off_bigCell_resolution


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (l : Fin BM.q), IsNull FA.Re.R.A {x | FA.pr (FA.Re.π x) ∈ BM.O l ∧ (FA.pr (FA.Re.π x) ∈ bdry BM.s ∨ ∃ p, FC.plk M (BM.F l) (FC.bvec BM l (FA.pr (FA.Re.π x))) (FA.Re.R.lift x x) p = 0)} := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.null_off_bigCell_resolution | exact GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.null_off_bigCell_resolution | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.null_off_bigCell_resolution <;> assumption)
end _root_.GlobalTheory.T
