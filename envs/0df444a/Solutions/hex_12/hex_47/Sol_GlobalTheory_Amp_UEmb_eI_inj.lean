-- Prove2me | solution 1 for GlobalTheory.Amp.UEmb.eI_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:16:32.808032+00:00
-- url     : https://prove2.me/submissions/8119af0c-d8a8-47e7-9e44-88f40b5ade93

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.UEmb
variable {k r : ℕ} (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))
namespace GlobalTheory.Amp.UEmb
theorem _root_.solution : eI k r a = eI k r b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    exact Fin.ext h'
  · intro h
    rw [h]
end GlobalTheory.Amp.UEmb
