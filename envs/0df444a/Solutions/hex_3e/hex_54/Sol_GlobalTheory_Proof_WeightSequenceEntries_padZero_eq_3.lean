-- Prove2me | solution 3 for GlobalTheory.Proof.WeightSequenceEntries.padZero_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:43:50.645174+00:00
-- url     : https://prove2.me/submissions/9a5a2fda-afa4-49b0-bc1d-83e1bf0def1e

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
theorem solution {a : ℕ} (b : ℕ) (ν : DomWeight a) (j : Fin b) :
    PaddedWittNormSquare.padZero b ν j = PaddedLastEntry.padZero b ν j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
