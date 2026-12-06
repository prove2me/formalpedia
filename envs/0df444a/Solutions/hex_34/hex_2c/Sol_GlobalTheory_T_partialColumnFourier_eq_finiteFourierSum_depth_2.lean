-- Prove2me | solution 2 for GlobalTheory.T.partialColumnFourier_eq_finiteFourierSum_depth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:28.333612+00:00
-- url     : https://prove2.me/submissions/35e26d18-ed3b-4d6b-971c-1f8accb730ae

import Mathlib
import Definitions.hex_93.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierEqFiniteFourierSumDepth
import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_7d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierEqFiniteFourierSumDepthStatement
import Theorems.hex_cb.hex_21.Thm_GlobalTheory_ColFourier_fourierInt_eq_fourierSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.ColFourier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (A C : Type) [Fintype A] [DecidableEq A] [DecidableEq C] (ψ : AddChar k Circle) (m : Measure k) (ϖ : kˣ), IsUnif ϖ → HasConductor ψ 1 → IsUnitVol m → ∀ (P : Finset C) (n : ℕ) (Φ : Matrix A C k → ℂ), IsNatDatum ϖ n Φ → fourierInt ψ m P Φ = fourierSum ψ ϖ n P Φ := by
  first | exact @GlobalTheory.ColFourier.fourierInt_eq_fourierSum | exact GlobalTheory.ColFourier.fourierInt_eq_fourierSum | (intros; apply GlobalTheory.ColFourier.fourierInt_eq_fourierSum <;> assumption)
end _root_.GlobalTheory.T
