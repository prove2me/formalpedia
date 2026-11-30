-- Prove2me | solution 1 for GlobalTheory.LatFacts.covAt_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:35:15.473414+00:00
-- url     : https://prove2.me/submissions/4c9e5a71-7f9f-405c-8435-43bdc2abbce0

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase Module
noncomputable section
open GlobalTheory GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.LatFacts
theorem _root_.solution {ι : Type} [Fintype ι] (b : Basis ι ℝ (VecInf E j)) :
    covAt E j (Submodule.span ℤ (Set.range b)) = volume.real (ZSpan.fundamentalDomain b) :=
  ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain b volume)
end GlobalTheory.LatFacts
