-- Prove2me | Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
-- name    : QED_M032_Linker
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-03T17:54:33.882242+00:00
-- url     : https://prove2.me/theorems/2dced774-7fa4-5baf-b952-ce515692aeef
-- title:
--   QED-M032: well-formedness and relocation for word-RAM programs
-- statement:
--   **Well-formedness and relocation for word-RAM programs.**
--
--   A word-RAM program is a finite list of unit-cost instructions, and a jump target is an absolute
--   program address.  Two structural notions make it possible to place one program inside another:
--
--   * `WFProg prog` holds when every jump target occurring in `prog` is an address inside `prog` and
--     the last instruction of `prog` is `halt`.  This is a harmless normalization: appending a `halt`
--     and replacing every out-of-range jump target by that final `halt` does not change the halting
--     behaviour or the output of the program.
--   * `relocProg off prog` is `prog` with every jump target shifted by `off`.  Placing the result at
--     offset `off` inside a larger program therefore preserves all internal control flow.
--
--   These are the standard relocation primitives used to link two word-RAM programs sequentially.  In
--   `OpenProblems.QEDM032.thin_prod_offline_algorithm` they let the algorithm dispatch on the inner
--   dimension `D`: the `D = 1` routine and the pruned five-term recursion are two well-formed programs,
--   and the dispatcher reads `D` from memory and relocates the appropriate one.
-- source:
--   Standard word-RAM program composition (jump-target relocation and halting normalization); used in the proof of Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, Theorem 5.1, pp. 14-16, to dispatch the D = 1 routine and the pruned recursion.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032

/-!
# QED-M032: well-formedness and relocation for word-RAM programs

This file records two harmless structural notions used to combine word-RAM programs:

* `WFProg prog` says that every jump target of `prog` lies inside `prog` and that the last
  instruction is `halt`.  Every program can be brought into this form by appending a `halt` and
  replacing out-of-range jump targets by that final `halt`, without changing the run.
* `relocProg off prog` shifts every jump target of `prog` by `off`, so that `prog` can be placed
  at offset `off` inside a larger program.

They are used in `thin_prod_offline_algorithm` to dispatch between the `D = 1` routine and the
pruned recursion on the same input encoding.
-/

namespace OpenProblems.QEDM032

/-- The jump target of an instruction, if it is a jump. -/
def wrJumpTarget : WRInstr → Option ℕ
  | .jmp t => some t
  | .jz _ t => some t
  | .jlt _ _ t => some t
  | _ => none

/-- A program is well formed if every jump target lies inside it and it ends with `halt`. -/
def WFProg (prog : List WRInstr) : Prop :=
  (∀ (i : ℕ) (ins : WRInstr) (t : ℕ),
      prog[i]? = some ins → wrJumpTarget ins = some t → t < prog.length) ∧
    prog.getLast? = some .halt

/-- Shift the jump targets of an instruction by `off`. -/
def shiftIns (off : ℕ) : WRInstr → WRInstr
  | .jmp t => .jmp (t + off)
  | .jz a t => .jz a (t + off)
  | .jlt a b t => .jlt a b (t + off)
  | ins => ins

/-- Relocate a program's jumps by `off`. -/
def relocProg (off : ℕ) (prog : List WRInstr) : List WRInstr := prog.map (shiftIns off)

end OpenProblems.QEDM032


