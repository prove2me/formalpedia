-- Prove2me | solution 1 for GlobalTheory.VertChart.mdel_T_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:30.18439+00:00
-- url     : https://prove2.me/submissions/2ed37d1e-eb53-4338-bdd8-09ea880f341c

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
import Theorems.hex_0d.hex_dd.Thm_GlobalTheory_VertChart_T_up
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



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
    (hy : y ∈ Y) (ξ : E) : Up (mdel (fun x => (A x)⁻¹ * e x) y ξ) := by
  intro a b hab
  rw [mdel_apply, del_congr (g := fun _ => (0 : ℂ))]
  · simp
  · exact Filter.mem_of_superset (hF.isOpen.mem_nhds hy) fun x hx => T_up hF hE hx hab
end GlobalTheory.VertChart
