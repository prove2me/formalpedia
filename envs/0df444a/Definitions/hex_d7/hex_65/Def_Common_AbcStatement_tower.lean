-- Prove2me | Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower
-- name    : Common_AbcStatement_tower
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:31:58.081901+00:00
-- url     : https://prove2.me/theorems/d76585d0-0c94-5de6-92e1-d31d456efe7b
-- title:
--   Iterated tower of twos
-- statement:
--   A function of a height $h$ and a number $x$ that applies $y \mapsto 2^y$ to $x$ exactly $h$ times.
-- source:
--   alpo.ge/statements_only, AbcInequalityFields.lean:31 (identical copy shared by AbcInequalityFields.lean, AbcInequalityRationals.lean, ClassGroupsAndFields.lean, ErdosSzemeredi.lean, SkolemProblem.lean, SzpiroConjecture.lean, SzpiroConjectureSharp.lean, VojtaConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
section
namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x


