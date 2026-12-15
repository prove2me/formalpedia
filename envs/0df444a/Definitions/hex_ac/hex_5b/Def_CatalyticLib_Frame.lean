-- Prove2me | Definitions.hex_ac.hex_5b.Def_CatalyticLib_Frame
-- name    : CatalyticLib_Frame
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-15T21:23:29.970924+00:00
-- url     : https://prove2.me/theorems/ac5bc99f-1ae1-5e7b-9056-c495e8078d4d
-- title:
--   Register macros: counting a run of input bits, and head-free programs
-- statement:
--   The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$, a two-way input head, a head on the catalytic tape and an append-only output.
--
--   - `countProg r` increments register $r$ and moves the input head right as long as the input symbol under the head is `true`. It reads a unary field of the input.
--   - `opNoCat` holds of an operation that is not a catalytic head move, and `noCat` of a program all of whose operations satisfy it. Such a program may read and write the catalytic tape but never moves its head.
--
--   Their specifications are `countProg_spec` and `exec_ch_of_noCat`.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticLib
open CatalyticMatching.Impl

variable {R : ℕ}

/-- Count the run of `true`s under the input head into `r`, moving the head right. -/
def countProg (r : Fin R) : Prog R :=
  .loop (.inSym (some true)) (.seq (.op (.inc r)) (.op .inR))

/-- The operation does not move the catalytic head. -/
def opNoCat : Op R → Prop
  | .catL => False
  | .catR => False
  | _ => True

/-- The program never moves the catalytic head. -/
def noCat : Prog R → Prop
  | .skip => True
  | .op o => opNoCat o
  | .seq p q => noCat p ∧ noCat q
  | .ite _ p q => noCat p ∧ noCat q
  | .loop _ p => noCat p

end CatalyticLib


