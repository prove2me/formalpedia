-- Prove2me | Definitions.hex_62.hex_29.Def_DynApproxIdx_Main_NativeSingletonRowWrite
-- name    : DynApproxIdx_Main_NativeSingletonRowWrite
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:56:03.642225+00:00
-- url     : https://prove2.me/theorems/622981cf-17c6-56ab-84b6-c7f409a8f954
-- title:
--   Writing a measured singleton row and its companion on the RAM
-- statement:
--   The fixed loop body reads the pass layout and its side bit, writes a singleton leaf and its measured companion, and commits the source and population of the directory row in 44 natural evaluation steps. All high cells outside the write set are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_5e.hex_7a.Def_DynApproxIdx_Main_NativeSingletonVocabulary

namespace DynApproxIdx.Main.NativeSingletonRowWrite
open RangeTree.RAM FixedScaleController NativeSingletonVocabulary
open RangeTree.RAM.Expr (reg)
open FixedScaleController.Source (constant register)
open NativeNumericFormation (wordsAt)

def source (start j : ℕ) := start + 13*j

def companion (r : PassRow) (p : ℕ) := r.companion + 32*p

def sourceWords (id : ℕ) (bit : Bool) : List ℕ :=
  [0,id,bit.toNat+1,1,1,0,0,1,bit.toNat+1,1,1,0,1]

def viewWords (id : ℕ) (bit : Bool) : List ℕ :=
  [1,0,0,0,0,1,1,1,1,1,1,1,1,id+1,id+1,1,1,bit.toNat,bit.toNat]

def sourceFields : List Source :=
  [constant 0,register 2,register 7,constant 1,constant 1,constant 0,constant 0,
    constant 1,register 7,constant 1,constant 1,constant 0,constant 1]

def viewFields : List Source :=
  [constant 1,constant 0,constant 0,constant 0,constant 0,constant 1,constant 1,
    constant 1,constant 1,constant 1,constant 1,constant 1,constant 1,
    register 3,register 3,constant 1,constant 1,register 6,register 6]

def rowFields : List Source := [register 4,constant 1]

def readSide : Cmd :=
  .ifLt 0 (reg 6) (.set 6 (.load (reg 6+reg 2))) (.set 6 0)

def body : Cmd := cmds [
  .set 1 (160+5*reg 0), .set 2 ((reg 0+1)/2), .set 3 (reg 2+1),
  .set 4 (.load (.lit (header+8))+13*reg 0),
  .set 5 (.load (reg 1+4)+32*reg 4), .set 6 (.load (reg 1+3)),
  readSide, .set 7 (reg 6+1),
  fields 4 0 sourceFields, fields 5 0 viewFields, fields 1 0 rowFields,
  .set 0 (reg 0+1)]

def Ready (r : PassRow) (id : ℕ) (bit : Bool) (m : ℕ → ℕ) : Prop :=
  (r.side = 0 → bit = false) ∧ (0 < r.side → 128 ≤ r.side ∧ m (r.side+id) = bit.toNat)

def updated (r : PassRow) (p : ℕ) : PassRow := {r with source := p, population := 1}

def Wrote (r : PassRow) (p j : ℕ) (bit : Bool) (m : ℕ → ℕ) : Prop :=
  rowAt m directory j (updated r p) ∧ wordsAt m p (sourceWords (label j) bit) ∧
  wordsAt m (companion r p) (viewWords (label j) bit)

def Spec : Prop :=
  body.room ∧
  ∀ (R start j : ℕ) (r : PassRow) (bit : Bool) (s : NatState),
    let p := source start j
    let q := companion r p
    rowAddress directory j+5 ≤ start → p+13 ≤ q → q+19 < R → r.side < R →
    s.mem 0 = j → s.mem (header+8) = start → rowAt s.mem directory j r →
    Ready r (label j) bit s.mem →
    ∃ d, BEval R body s 44 d ∧ d.mem 0 = j+1 ∧ d.input=s.input ∧ d.output=s.output ∧
      Wrote r p j bit d.mem ∧
      ∀ i, 128 ≤ i → (i<rowAddress directory j ∨ rowAddress directory j+2 ≤ i) →
        (i<p ∨ p+13 ≤ i) → (i<q ∨ q+19 ≤ i) → d.mem i=s.mem i

end DynApproxIdx.Main.NativeSingletonRowWrite


