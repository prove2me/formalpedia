-- Prove2me | Definitions.hex_5e.hex_7a.Def_DynApproxIdx_Main_NativeSingletonVocabulary
-- name    : DynApproxIdx_Main_NativeSingletonVocabulary
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:52:20.244024+00:00
-- url     : https://prove2.me/theorems/5e7aac1b-3e4e-534f-bbdd-7b08ebee577b
-- title:
--   A canonical singleton parse and its shared interning dictionary
-- statement:
--   For a one-letter text, iterated interning of the letter and its unary powers gives a canonical vocabulary and a table modeling it. Under any half-pass choices this vocabulary gives faithful singleton contexts and sound measured trees for all rows, with the specified names and decoding.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeSingletonVocabulary
open OrderedNameTable MeasuredSequence NumericParsePass NativeFaithfulExtend

/-- Level zero sees a letter; each run introduces a fresh unary power. -/
def token (a : ℕ) : ℕ → ParseSymbol
  | 0 => .letter a
  | i+1 => .power (token a i) 1

def key (a : ℕ) : ℕ → Key
  | 0 => .letter a
  | i+1 => .power i 1

def vocabulary (a n : ℕ) := (List.range n).map (token a)

def dictionary (a : ℕ) : ℕ → Table
  | 0 => none
  | i+1 => (intern (dictionary a i) (key a i)).2

def label (j : ℕ) := (j+1)/2

def operation (left : ℕ → Finset ParseSymbol) (j : ℕ) : FragmentPass :=
  if j%2 = 0 then .runs else .half (left (j/2))

def side (left : ℕ → Finset ParseSymbol) (a j : ℕ) : Bool :=
  if j%2 = 0 then false else decide (token a (label j) ∈ left (j/2))

/-- The measured source stores a token id, arity, width and side.
These are coordinates in the parse, separate from the dictionary keys. -/
def leaf (id : ℕ) (bit : Bool) : Node :=
  tip orderOps (MeasuredSpliceCompanion.entry id 1 1 bit)

def row (left : ℕ → Finset ParseSymbol) (a j : ℕ) : Table :=
  some (leaf (label j) (side left a j))

def Spec : Prop :=
  (∀ a n, models (dictionary a n) (vocabulary a n) ∧
    count (dictionary a n) = n ∧
    (intern (dictionary a n) (key a n)).1 = n ∧
    (∀ e, e ∈ flatten (dictionary a n) ↔ ∃ i < n, e = (key a i,i))) ∧
  (∀ a n i, i < n → (vocabulary a n)[i]? = some (token a i) ∧
    vocDec (vocabulary a n) i = token a i ∧
    vocName (vocabulary a n) (token a i) = i ∧
    (token a i).spell = [a]) ∧
  ∀ left a n j, label j < n →
    let op := operation left j
    let x := row left a j
    let dec := vocDec (vocabulary a n)
    let name := vocName (vocabulary a n)
    Sound orderOps x ∧ NativeEditLayerNoLetter.NoLetter x ∧
    (∀ t ∈ x, PreparedParseContexts.faithful op dec name (SignatureArena.encode t)) ∧
    PreparedParseContexts.symbols dec x = [token a (label j)] ∧
    op.apply [token a (label j)] = [token a (label (j+1))]

end DynApproxIdx.Main.NativeSingletonVocabulary


