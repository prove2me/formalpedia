-- Prove2me | solution 1 for PositivityTheory.Xgp.block_hermitian_pullback.FlZero.isBlockMap_omitV
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:58.893505+00:00
-- url     : https://prove2.me/submissions/106ce4bd-b911-4787-89a9-90923a174601

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_42.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeightPolynomialWeightForm
import Definitions.hex_50.hex_84.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFlArith
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_b1.hex_c0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapOmitV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.block_hermitian_pullback
open PositivityTheory.Xgp.block_hermitian_pullback.FlZero
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem solution (q₀ : FlBlock Ψ N) :
    IsBlockMap (Subtype.val : {q : FlBlock Ψ N // q ≠ q₀} → FlBlock Ψ N) (omitV q₀) := by
  unfold IsBlockMap
  refine ⟨Subtype.val_injective, ?_, ?_, ?_⟩
  · rintro ⟨⟨q, hq⟩, i⟩ ⟨⟨q', hq'⟩, i'⟩ h
    change (⟨q, i⟩ : Sigma (FlIdx Ψ N)) = ⟨q', i'⟩ at h
    cases h
    rfl
  · intro p
    rfl
  · intro q hq
    obtain ⟨k, hk⟩ := hq
    have hne : q.1 ≠ q₀ := by
      rw [← hk]
      exact k.property
    exact ⟨⟨⟨q.1, hne⟩, q.2⟩, rfl⟩

