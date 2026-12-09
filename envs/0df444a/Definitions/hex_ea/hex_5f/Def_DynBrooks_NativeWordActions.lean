-- Prove2me | Definitions.hex_ea.hex_5f.Def_DynBrooks_NativeWordActions
-- name    : DynBrooks_NativeWordActions
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:21:25.237723+00:00
-- url     : https://prove2.me/theorems/ea5f70c1-eaaa-5889-b553-6e114860cf75
-- title:
--   Finite native word-action sequences realize their exact whole-memory transformer
-- statement:
--   A finite sequence of native literal loads, arithmetic, full-word copies, indirect loads and indirect stores, embedded in any host word-RAM program, realizes its mathematical memory function exactly. All program-counter prefixes advance one tick per emitted native instruction. This permits symbolic verification of the concrete page-allocation and compaction blocks.
-- source:
--   Compositional semantics for the finite physical word actions in fresh-row allocation, cache cleanup and compact relocation. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges

namespace DynBrooks

/-- Literal loads and straight-line native memory actions shared by allocation,
last-cache cleanup and swap-delete. A literal names a nonzero register because
the native binary-literal routine also reserves register zero. -/
inductive BankWordAction where
  | literal (dst val : ℕ)
  | one (dst : ℕ)
  | copy (dst src : ℕ)
  | add (dst left right : ℕ)
  | sub (dst left right : ℕ)
  | mul (dst left right : ℕ)
  | load (dst ptr : ℕ)
  | store (ptr src : ℕ)
  deriving DecidableEq

namespace BankWordAction

def valid : BankWordAction → Prop
  | .literal d _ => d≠0
  | _ => True

def emit : BankWordAction → Program
  | .literal d n => packedLiteral d n
  | .one d => [.one d]
  | .copy d r => [PhysicalBankChanges.wordCopy d r]
  | .add d x y => [.add d x y]
  | .sub d x y => [.sub d x y]
  | .mul d x y => [.mul d x y]
  | .load d p => [.load d p]
  | .store p s => [.store p s]

def applyMem {w} (op : BankWordAction) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  match op with
  | .literal d n => Function.update (Function.update m 0 1) d (BitVec.ofNat w n)
  | .one d => Function.update m d 1
  | .copy d r => Function.update m d (m r)
  | .add d x y => Function.update m d (m x+m y)
  | .sub d x y => Function.update m d (m x-m y)
  | .mul d x y => Function.update m d (m x*m y)
  | .load d p => Function.update m d (m (m p).toNat)
  | .store p s => Function.update m (m p).toNat (m s)

def code (ops : List BankWordAction) : Program := ops.flatMap emit

def execute {w} (ops : List BankWordAction) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  ops.foldl (fun m op => op.applyMem m) m

end BankWordAction

/-- An entire action list is its concrete word-memory function at the last
tick, including dynamic indirect stores and every literal's scratch word.
The PC advances exactly once per real instruction in every prefix. -/
def NativeWordActionsSpec : Prop :=
  ∀ (ops : List BankWordAction), (∀op∈ops, op.valid) → ∀ (P : Program) (e w : ℕ)
    (ω : ℕ → BitVec w) (s : Config w), s.pc=e → PackedCodeAt P e (BankWordAction.code ops) →
    (run P ω s (BankWordAction.code ops).length).mem=BankWordAction.execute ops s.mem ∧
    ∀u ≤ (BankWordAction.code ops).length,(run P ω s u).pc=e+u

end DynBrooks


