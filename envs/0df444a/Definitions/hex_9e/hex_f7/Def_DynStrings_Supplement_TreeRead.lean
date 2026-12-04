-- Prove2me | Definitions.hex_9e.hex_f7.Def_DynStrings_Supplement_TreeRead
-- name    : DynStrings_Supplement_TreeRead
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T22:02:08.517837+00:00
-- url     : https://prove2.me/theorems/9ef7d049-d9a9-5b6a-bc8f-d7720ace0f91
-- title:
--   Word-RAM layout for grammar retrieval
-- statement:
--   A grammar record stores its tag, the length of its expansion, and a payload. A terminal stores one character. A run holds a child pointer and a repetition count. A tuple holds an array of child pointers. A root cell points to a grammar record. A read certificate records a finite unfolding, its expanded string, the number of node visits, and the height of its unfolding. It permits distinct visits to share the same record. The retrieval program writes the characters to an output array and uses one linked continuation per open nonterminal.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 10.1 and Lemma 10.1. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

namespace DynStrings.Supplement

/-! The register and block layout for the read-only grammar traversal.
A root cell stores a symbol pointer at slot 0. A symbol block stores its tag, its expansion
length, and its payload in slots 0, 1 and 2. Terms have a character payload. Runs and tuples point
to a two-word descriptor. Its first word is the repeated child or the tuple's child array, and its
second word is the exponent or arity. -/

inductive Label
  | empty | visit | terminal | resume | pop | finish | firstRunChild
  deriving DecidableEq

inductive Line
  | mark (label : Label)
  | ins (i : Instr)
  | jumpIf (reg : ℕ) (label : Label)

def instructionWidth : Line → ℕ
  | .mark _ => 0
  | _ => 1

def labelPC (target : Label) : List Line → ℕ
  | [] => 0
  | .mark label :: rest => if target = label then 0 else labelPC target rest
  | line :: rest => instructionWidth line + labelPC target rest

def assemble (lines : List Line) : Program :=
  lines.filterMap fun line =>
    match line with
    | .mark _ => none
    | .ins i => some i
    | .jumpIf reg label => some (.bnz reg (labelPC label lines))

/-- Get: write the expanded string to a caller array using a linked stack of continuations.
A continuation is three words: parent symbol, next child index, and previous frame.
The program changes no symbol or root block. -/
def treeRead (emptyHandle : ℕ) : Program :=
  let output := 5
  let index := 6
  let node := 7
  let stack := 8
  let tag := 9
  let item := 10
  let test := 11
  let count := 12
  let nextChild := 13
  let previous := 14
  let zero := 15
  let one := 16
  let two := 17
  let three := 18
  let descriptor := 19
  assemble [
    .ins (.const zero 0),
    .ins (.const one 1),
    .ins (.const two 2),
    .ins (.const three 3),
    .ins (.const 2 emptyHandle),
    .ins (.eq test 0 2),
    .jumpIf test .empty,
    .ins (.load node 0 zero),
    .ins (.load count node one),
    .ins (.alloc output count),
    .ins (.mov index zero),
    .ins (.mov stack zero),
    .mark .visit,
    .ins (.load tag node zero),
    .ins (.eq test tag zero),
    .jumpIf test .terminal,
    .ins (.mov previous stack),
    .ins (.alloc stack three),
    .ins (.store stack zero node),
    .ins (.store stack two previous),
    .ins (.store stack one one),
    .ins (.load descriptor node two),
    .ins (.load item descriptor zero),
    .ins (.eq test tag one),
    .jumpIf test .firstRunChild,
    .ins (.load node item zero),
    .jumpIf one .visit,
    .mark .firstRunChild,
    .ins (.mov node item),
    .jumpIf one .visit,
    .mark .terminal,
    .ins (.load item node two),
    .ins (.store output index item),
    .ins (.bin .add index index one),
    .mark .resume,
    .ins (.eq test stack zero),
    .jumpIf test .finish,
    .ins (.load node stack zero),
    .ins (.load nextChild stack one),
    .ins (.load descriptor node two),
    .ins (.load count descriptor one),
    .ins (.eq test nextChild count),
    .jumpIf test .pop,
    .ins (.bin .add previous nextChild one),
    .ins (.store stack one previous),
    .ins (.load tag node zero),
    .ins (.load item descriptor zero),
    .ins (.eq test tag one),
    .jumpIf test .firstRunChild,
    .ins (.load node item nextChild),
    .jumpIf one .visit,
    .mark .pop,
    .ins (.load previous stack two),
    .ins (.free stack),
    .ins (.mov stack previous),
    .jumpIf one .resume,
    .mark .empty,
    .ins (.alloc output zero),
    .mark .finish,
    .ins (.mov 0 output),
    .ins .halt
  ]

/-- The frozen part of the heap contains the immutable grammar records.
A branch's children may share records, and a run uses one pointer for
every copy of its child. -/
structure ReadBranch {w : ℕ} (frozen : Mem w) (node : ℕ) {n : ℕ}
    (children : Fin n → ℕ) : Prop where
  arity : 2 ≤ n
  fits : n < 2 ^ w
  blocks :
    ∃ (descriptor : ℕ) (S R : Block w),
      node < frozen.next ∧ descriptor < frozen.next ∧
      frozen.heap node = some S ∧ frozen.heap descriptor = some R ∧
      2 < S.size ∧ 1 < R.size ∧ S.data 2 = .ptr descriptor ∧
      R.data 1 = .word (BitVec.ofNat w n) ∧
      ((S.data 0 = .word 1 ∧ ∃ child, R.data 0 = .ptr child ∧ ∀ i, children i = child) ∨
       (S.data 0 = .word 2 ∧ ∃ (array : ℕ) (C : Block w),
         array < frozen.next ∧ frozen.heap array = some C ∧ n ≤ C.size ∧
         R.data 0 = .ptr array ∧ ∀ i : Fin n, C.data i.val = .ptr (children i)))

def childText {α : Type} {n : ℕ} (xs : Fin n → List α) (i : ℕ) : List α :=
  ((List.ofFn xs).drop i).flatten

def childNodes {n : ℕ} (counts : Fin n → ℕ) (i : ℕ) : ℕ :=
  ((List.ofFn counts).drop i).sum

/-- A read certificate for a record, with its expansion and the number of
visits in its unfolded tree. The certificate does not need a separate
memory block for each visit. -/
inductive ReadableTree {w : ℕ} (frozen : Mem w) :
    ℕ → List (BitVec w) → ℕ → ℕ → Prop
  | leaf (node : ℕ) (S : Block w) (a : BitVec w)
      (below : node < frozen.next) (found : frozen.heap node = some S)
      (size : 2 < S.size) (tag : S.data 0 = .word 0)
      (hlen : S.data 1 = .word 1) (letter : S.data 2 = .word a) :
      ReadableTree frozen node [a] 1 0
  | branch (node : ℕ) (S : Block w) (n : ℕ) (children : Fin n → ℕ)
      (texts : Fin n → List (BitVec w)) (costs depths : Fin n → ℕ)
      (layout : ReadBranch frozen node children)
      (found : frozen.heap node = some S)
      (hlen : S.data 1 = .word (BitVec.ofNat w (childText texts 0).length))
      (reads : ∀ i : Fin n, ReadableTree frozen (children i) (texts i) (costs i) (depths i)) :
      ReadableTree frozen node (childText texts 0) (1 + childNodes costs 0) (1 + Finset.univ.sup depths)

end DynStrings.Supplement


