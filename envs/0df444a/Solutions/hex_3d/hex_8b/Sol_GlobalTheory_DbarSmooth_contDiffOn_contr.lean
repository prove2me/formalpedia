-- Prove2me | solution 1 for GlobalTheory.DbarSmooth.contDiffOn_contr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:20:50.025645+00:00
-- url     : https://prove2.me/submissions/788ed836-ecb7-439c-ba3a-7ac0004e5adc

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DbarSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.DbarSmooth
theorem _root_.solution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} (i : Fin m)
    {U : Set X} {F : X → Ext m} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun x => contr i (F x)) U := by
  rw [contDiffOn_pi]
  intro S
  by_cases hS : i ∈ S
  · simp only [contr, hS, if_true]
    exact contDiffOn_const
  · simp only [contr, hS, if_false]
    exact contDiffOn_const.mul (contDiffOn_pi.1 hF _)
end GlobalTheory.DbarSmooth
