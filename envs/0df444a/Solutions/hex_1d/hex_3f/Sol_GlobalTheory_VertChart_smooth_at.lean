-- Prove2me | solution 1 for GlobalTheory.VertChart.smooth_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:14:47.298922+00:00
-- url     : https://prove2.me/submissions/7c7a248a-ca84-432b-a448-f317e9793ceb

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.VertChart
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι]
variable {n : ℕ} {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E}
  {π : E → ι → ℂ} {A e : E → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.VertChart
theorem _root_.solution (hF : IsFlagFamily Y U π A) (hE : IsUnitaryFlagFrame Y H π A e) {y : E}
    (hy : y ∈ Y) : MContDiffAt 1 A y ∧ MContDiffAt 1 e y := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · exact (((hF.hol_frame a b).contDiffAt (hF.isOpen.mem_nhds hy)).restrict_scalars ℝ).of_le
      (by norm_cast)
  · exact ((hE.smooth a b).contDiffAt (hF.isOpen.mem_nhds hy)).of_le (by norm_cast)
end GlobalTheory.VertChart
