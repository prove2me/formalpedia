-- Prove2me | Definitions.hex_b9.hex_90.Def_VSubmissionOAICombinatoricsProgressionColoringCyclicBasic
-- name    : VSubmissionOAICombinatoricsProgressionColoringCyclicBasic
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T07:13:38.112133+00:00
-- url     : https://prove2.me/theorems/b990374f-315e-517f-9550-e66e1c64f611
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.CyclicBasic
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.CyclicBasic` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib.Data.ZMod.Basic

namespace OAI

/-! The common nonzero-step cyclic avoidance predicate. Colors are generic so
the constructed Boolean coloring and finite-cardinality transfers use the same
definition without a color conversion. -/

universe uAlpha

namespace QuantitativeVanDerWaerden

def CyclicAvoids {N : ℕ} {α : Type uAlpha} (C : ZMod N → α) (k : ℕ) : Prop :=
  ∀ a d, d ≠ 0 → ¬ (∀ j < k, C (a + (j : ZMod N) * d) = C a)

end QuantitativeVanDerWaerden

end OAI


