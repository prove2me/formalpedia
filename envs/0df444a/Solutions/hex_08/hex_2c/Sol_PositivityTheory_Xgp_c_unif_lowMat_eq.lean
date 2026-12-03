-- Prove2me | solution 1 for PositivityTheory.Xgp.c_unif.lowMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T04:03:15.511441+00:00
-- url     : https://prove2.me/submissions/9f607abe-dca8-4f36-8dcf-d7939b124ac0

import Mathlib
import Definitions.hex_59.hex_94.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsHoloOnOfGerm
import Definitions.hex_ef.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameLUMinorValue
import Definitions.hex_e9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockLUFactorizationStatement
import Definitions.hex_d3.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameMinorValueFormulaStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_0e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFlagPointInOrbitStatement
import Definitions.hex_b2.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointTriangularChangeOrbitStatement
import Definitions.hex_9a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorPropertiesStatement
import Definitions.hex_6b.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFirst
import Definitions.hex_90.hex_7b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticAtFlagPt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_unif
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n : ℕ}
variable (BM : BaseMetric M n) {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {pr : X → BM.Rb.X}
namespace PositivityTheory.Xgp.c_unif
theorem _root_.solution {c : LowIdx Ψ N j → ℂ} {τ : Ψ} {L : Matrix (Fin N) (Fin N) ℂ} (hb : IsBlockDiag j L)
    (hL : IsLowerUni L) (h : ∀ (a b : Fin N) (e : b < a ∧ ((a : ℕ) < N - j ↔ (b : ℕ) < N - j)), c ⟨(τ, a, b), e⟩ = L a b) :
    lowMat c τ = L := by
  ext a b
  unfold lowMat
  split_ifs with h1 h2
  · exact h a b h1
  · rw [h2, hL.1]
  · rcases lt_or_gt_of_ne h2 with e | e
    · exact (hL.2 a b e).symm
    · exact (hb a b fun e' => h1 ⟨e, e'⟩).symm
end PositivityTheory.Xgp.c_unif
