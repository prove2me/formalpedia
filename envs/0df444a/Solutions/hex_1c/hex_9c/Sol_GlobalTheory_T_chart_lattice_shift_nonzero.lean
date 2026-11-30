-- Prove2me | solution 1 for GlobalTheory.T.chart_lattice_shift_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:20:25.584128+00:00
-- url     : https://prove2.me/submissions/475ce5e6-5bb8-4ebb-8878-be788b9f63b0

import Mathlib
import Definitions.hex_11.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLatticeShiftNonzero
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_d4.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLatticeShiftNonzeroStatement
import Theorems.hex_48.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_PB_section_sub_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (α : K → ℤ) (dβ : K → ℕ), (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → (∃ k : ℕ, 1 ≤ k ∧ ∃ e ∈ chartLat y (fun κ => (k : ℤ) * α κ - 1) 1, e ≠ 0) → ∃ k : ℕ, 1 ≤ k ∧ ∃ e ∈ chartLat y (fun κ => (k : ℤ) * α κ - 1 - dβ κ) 1, e ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.section_sub_degree | exact GlobalTheory.CompanionTheory.Ar.PB.section_sub_degree | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.section_sub_degree <;> assumption)
end _root_.GlobalTheory.T
