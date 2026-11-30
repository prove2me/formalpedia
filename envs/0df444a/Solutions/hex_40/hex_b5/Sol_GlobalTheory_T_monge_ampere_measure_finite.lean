-- Prove2me | solution 1 for GlobalTheory.T.monge_ampere_measure_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:57.909391+00:00
-- url     : https://prove2.me/submissions/69dd491e-b4ce-4341-9c69-aeb5e154b658

import Mathlib
import Definitions.hex_48.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereMeasureFinite
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_51.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereMeasureFiniteStatement
import Theorems.hex_f3.hex_47.Thm_GlobalTheory_maMeasure_lt_top_of_locally_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (Φ : Fin e → LocPot X) (O : Set X), IsOpen O → (∀ (j : Fin A.n) (x : X), x ∈ (A.chart j).source → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∫⁻ y in (A.chart j).target ∩ (A.chart j).symm ⁻¹' (V ∩ O), ENNReal.ofReal (locDens A Φ j y) < ⊤) → maMeasure A Φ O < ⊤ := by
  first | exact @GlobalTheory.maMeasure_lt_top_of_locally_finite | exact GlobalTheory.maMeasure_lt_top_of_locally_finite | (intros; apply GlobalTheory.maMeasure_lt_top_of_locally_finite <;> assumption)
end _root_.GlobalTheory.T
