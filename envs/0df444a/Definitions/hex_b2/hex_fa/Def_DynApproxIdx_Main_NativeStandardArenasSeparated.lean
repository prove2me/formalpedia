-- Prove2me | Definitions.hex_b2.hex_fa.Def_DynApproxIdx_Main_NativeStandardArenasSeparated
-- name    : DynApproxIdx_Main_NativeStandardArenasSeparated
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:19:21.529813+00:00
-- url     : https://prove2.me/theorems/b2fa7916-2bc4-5ab9-94ef-12cda52d0c31
-- title:
--   The standard measured arenas are separated
-- statement:
--   With the run companion plane at U and the half companion plane at 34U, the two standard measured arenas are separated once their shared jobs region starts at or above 66U+32: every jobs region lies above both companion planes and the planes are disjoint.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit
import Definitions.hex_95.hex_1b.Def_DynApproxIdx_Main_NativeParseLevelsKeep

namespace DynApproxIdx.Main.NativeStandardArenasSeparated

/-- The standard measured arenas are separated once the jobs region starts above both companion
planes. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (R B jobs U H : ℕ),66*U+32 ≤ jobs →
    NativeParseLevelsKeep.Separated ops (NativeParseLevelsInit.arenas R B jobs U H) H
end DynApproxIdx.Main.NativeStandardArenasSeparated


