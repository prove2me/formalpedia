-- Prove2me | Definitions.hex_c3.hex_ab.Def_P07VariablePermutation
-- name    : P07VariablePermutation
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T17:25:16.881584+00:00
-- url     : https://prove2.me/theorems/c3ab113a-03ef-572b-bd82-3809b8c0783a
-- title:
--   Permutation of eight-variable four-form coefficients
-- statement:
--   Relabel coefficients by a permutation of the eight variables.
-- source:
--   Variable-relabeling step in the P07 four-form rank-spectrum analysis; uses the public definitions from https://prove2.me/theorems/c060ee40-a3d2-5636-a3fe-8a36de85a051.

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Mathlib.Logic.Equiv.Fintype
set_option autoImplicit false
namespace P07FourForm.Permutation
abbrev Field := ZMod 2
abbrev Support := Finset (Fin 8)

def rename (g : Support → Field) (σ : Equiv.Perm (Fin 8)) : Support → Field :=
  fun s => g (s.map σ.toEmbedding)


end P07FourForm.Permutation


