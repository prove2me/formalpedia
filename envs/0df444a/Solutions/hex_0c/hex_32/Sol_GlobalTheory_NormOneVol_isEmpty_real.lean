-- Prove2me | solution 1 for GlobalTheory.NormOneVol.isEmpty_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:20:24.744673+00:00
-- url     : https://prove2.me/submissions/fc9d8bc9-011b-4d71-8038-6febdd66af34

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
variable (E : Type) [Field E] [NumberField E]
open NumberField.mixedEmbedding NumberField.InfinitePlace
variable {E}
namespace GlobalTheory.NormOneVol
theorem _root_.solution (hE : IsTotallyComplex E) : IsEmpty {w : InfinitePlace E // IsReal w} :=
  ⟨fun w => not_isReal_iff_isComplex.2 (hE.isComplex w.1) w.2⟩
end GlobalTheory.NormOneVol
