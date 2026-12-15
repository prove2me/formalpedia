-- Prove2me | Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
-- name    : Young_Carleson_Data_ENNReal
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:06.658605+00:00
-- url     : https://prove2.me/theorems/3902e66f-cb9f-59d5-ac0b-3e388131f58c
-- title:
--   Carleson project: Data.ENNReal
-- statement:
--   Definitions and instances from the Carleson formalisation project (https://github.com/fpvandoorn/carleson, Apache 2.0, commit d72f761), file `Data.ENNReal`, vendored as a dependency of Young's convolution inequality.
--
--   This bundle declares no new constants; it carries the module's global attributes and exports.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/Data/ENNReal.lean

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic

-- Upstreaming status: lemmas seem useful; proofs may need some polish.
-- At least three or four distinct PRs.

/-! ## `ENNReal` manipulation lemmas -/

section

open Function Set Bornology
open scoped NNReal

variable {α ι : Type*} {s : Set ι} {t : Finset α}

namespace ENNReal

attribute [simp] ofReal_of_nonpos
-- protect ENNReal.mul_le_mul_left







-- unused


-- unused






variable {E : Type*} [SeminormedAddCommGroup E]














end ENNReal


