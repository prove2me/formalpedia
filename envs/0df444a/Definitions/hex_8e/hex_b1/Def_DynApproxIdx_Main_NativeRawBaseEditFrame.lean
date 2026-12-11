-- Prove2me | Definitions.hex_8e.hex_b1.Def_DynApproxIdx_Main_NativeRawBaseEditFrame
-- name    : DynApproxIdx_Main_NativeRawBaseEditFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:58:39.576094+00:00
-- url     : https://prove2.me/theorems/8eb1ef38-bc61-51f9-afcf-b531325c0eed
-- title:
--   Preserve the updated raw-tree image across low header writes
-- statement:
--   The complete physical edited-text representation survives writes outside the live tree, inverse and width planes and its five dedicated controller fields.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_fa.hex_b9.Def_DynApproxIdx_Main_NativeFallbackEditFrame

namespace DynApproxIdx.Main.NativeRawBaseEditFrame
open RangeTree.RAM
open OrderedNameTable (Table)
open NativeLetterIngress (Edit)
open NativeRawBaseEdit (ResultImage)
open FixedScaleController (header directory)

def kept (j : ℕ) : Prop := 160 < j ∨ j∈[header+3,header+8,header+9,header+10,directory]

def Spec : Prop :=
  ∀ (R B top wb rb i id : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (s d : NatState), 160 < wb → 160 < rb → top < R →
      ResultImage R B top wb rb i id t L e old T s → (∀j,kept j → d.mem j=s.mem j) →
      ResultImage R B top wb rb i id t L e old T d ∧ d.mem directory<R
end DynApproxIdx.Main.NativeRawBaseEditFrame


