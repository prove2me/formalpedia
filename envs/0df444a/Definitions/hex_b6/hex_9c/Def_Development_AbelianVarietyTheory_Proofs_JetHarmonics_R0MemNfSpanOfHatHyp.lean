-- Prove2me | Definitions.hex_b6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_R0MemNfSpanOfHatHyp
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_R0MemNfSpanOfHatHyp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:54:12.180056+00:00
-- url     : https://prove2.me/theorems/b69cabad-8d18-4955-81b5-da39184317cb
-- title:
--   R0 Mem Nf Span Of Hat Hyp
-- statement:
--   Definitions and structural lemmas for R0 Mem Nf Span Of Hat Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/R0MemNfSpanOfHatHyp.lean

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
namespace GlobalTheory.HatNF.HatCommutators
section lists
variable {A : Type} [Ring A]
end lists
variable {A : Type} [Ring A] [Algebra ℂ A]
section level
variable {r : ℕ} (L : LevelData A r)
end level
variable [StarRing A] {P : M.Par} (d : Q.NFData P A)
end GlobalTheory.HatNF.HatCommutators
namespace GlobalTheory.HatNF
open HatCommutators
end GlobalTheory.HatNF


