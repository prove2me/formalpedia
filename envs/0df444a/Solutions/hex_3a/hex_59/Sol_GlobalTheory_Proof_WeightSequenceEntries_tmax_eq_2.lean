-- Prove2me | solution 2 for GlobalTheory.Proof.WeightSequenceEntries.tmax_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:29:42.613411+00:00
-- url     : https://prove2.me/submissions/b3366d48-75b9-4647-b971-41ba83933334

import Mathlib
import Definitions.hex_73.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedWittNormSquare
import Definitions.hex_44.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedLastEntry
import Definitions.hex_ef.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSequenceGuards

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.WeightSequenceEntries
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.Proof.WeightSequenceEntries
theorem _root_.solution {ι : Type} [Fintype ι] {a : ℕ} (b : ℕ) (ν : ι → DomWeight a) (Om : ι → ℝ) (S : ℝ) :
    PaddedWittNormSquare.tmax b ν Om S = PaddedLastEntry.tmax b ν S Om := rfl
end GlobalTheory.Proof.WeightSequenceEntries
