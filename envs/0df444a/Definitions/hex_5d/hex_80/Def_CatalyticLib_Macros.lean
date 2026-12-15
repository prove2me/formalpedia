-- Prove2me | Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros
-- name    : CatalyticLib_Macros
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-15T21:14:11.713287+00:00
-- url     : https://prove2.me/theorems/5d80a108-9093-59a9-b37b-ce9d62d18f90
-- title:
--   Register macros: logarithm, division and multiplication
-- statement:
--   The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output. Operations are increment, decrement, clear, move, add, subtract, shift left, shift right, head moves, a catalytic write and an emit; programs are built from operations by sequencing, conditionals and loops.
--
--   Three small programs over $R$ registers, written once so that every register program on the platform can call them.
--
--   - `logProg src dst tmp` computes $\lfloor\log_2 \mathrm{src}\rfloor$ into `dst` by shifting a copy in `tmp` right until it is zero.
--   - `divProg num b q` computes $\lfloor \mathrm{num}/b\rfloor$ into `q` by repeated subtraction, consuming `num`.
--   - `mulProg a b dst cnt` computes $a\cdot b$ into `dst` by repeated addition, using `cnt` as a counter.
--
--   Their specifications are the theorems `logProg_spec`, `divProg_spec` and `mulProg_spec`.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticLib
open CatalyticMatching.Impl

variable {R : ℕ}

/-- `dst := Nat.log 2 src`, clobbering `tmp`. -/
def logProg (src dst tmp : Fin R) : Prog R :=
  .seq (.op (.mov tmp src)) (.seq (.op (.shr tmp)) (.seq (.op (.clr dst))
    (.loop (.neg (.zero tmp)) (.seq (.op (.inc dst)) (.op (.shr tmp))))))

/-- `q := num / b`, clobbering `num`. -/
def divProg (num b q : Fin R) : Prog R :=
  .seq (.op (.clr q)) (.loop (.neg (.lt num b)) (.seq (.op (.sub num b)) (.op (.inc q))))

/-- `dst := a * b`, clobbering `cnt`. -/
def mulProg (a b dst cnt : Fin R) : Prog R :=
  .seq (.op (.mov cnt a)) (.seq (.op (.clr dst))
    (.loop (.neg (.zero cnt)) (.seq (.op (.add dst b)) (.op (.dec cnt)))))

end CatalyticLib


