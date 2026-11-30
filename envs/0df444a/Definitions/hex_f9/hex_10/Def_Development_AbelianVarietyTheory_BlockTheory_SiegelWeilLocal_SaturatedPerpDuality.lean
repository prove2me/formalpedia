-- Prove2me | Definitions.hex_f9.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SaturatedPerpDuality
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SaturatedPerpDuality
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:13:50.619054+00:00
-- url     : https://prove2.me/theorems/f910e243-5d4b-545f-bc9d-89cf672de99d
-- title:
--   Saturated Perp Duality
-- statement:
--   Definitions and structural lemmas for Saturated Perp Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/SaturatedPerpDuality.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.SaturatedPerpDuality
open Formalism.MainNotions.S GlobalTheory.Count
def SatIn (I : AutInst) (x : I.GA) (S : Submodule (𝓞 I.E) (Fin I.n → I.E)) : Prop :=
  Formalism.HN.IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) S
def StepDuality : Prop :=
  ∀ (I : AutInst) (x : I.GA),
    Formalism.HN.ht (bas I) (frm I x) (lamX I x) = 1 ∧
    (1 ≤ I.n → Formalism.HN.largestSize (bas I) (frm I x) (lamX I x) = 1 / least I x) ∧
    (∀ t : ℝ, 0 < t →
      perpIn I x (stepLe I x t) = stepLt I x (1 / t) ∧
      perpIn I x (stepLt I x t) = stepLe I x (1 / t)) ∧
    (∀ S : Submodule (𝓞 I.E) (Fin I.n → I.E), SatIn I x S →
      SatIn I x (perpIn I x S) ∧
      Formalism.HN.rkK (perpIn I x S) + Formalism.HN.rkK S = I.n ∧
      perpIn I x (perpIn I x S) = S) ∧
    (∀ S S' : Submodule (𝓞 I.E) (Fin I.n → I.E), SatIn I x S → SatIn I x S' → S ≤ S' →
      Formalism.HN.htQ (bas I) (frm I x) (perpIn I x S) (perpIn I x S') =
        1 / Formalism.HN.htQ (bas I) (frm I x) S' S)
end GlobalTheory.IndefiniteRowSideFullHecke.SaturatedPerpDuality


