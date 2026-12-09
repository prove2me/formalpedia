-- Prove2me | Definitions.hex_e0.hex_b9.Def_DynApproxIdx_Main_NativeAnchorKeyCompare
-- name    : DynApproxIdx_Main_NativeAnchorKeyCompare
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:55:28.571031+00:00
-- url     : https://prove2.me/theorems/e0b9d5cc-8c79-5d08-9982-a64475b273f0
-- title:
--   Physical comparison of forward and reversed dynamic text slices
-- statement:
--   On two literal slices of arbitrary persistent text versions the native command returns the exact sorted-prefix-search Boolean and the common-prefix length. It handles both search endpoints, both directions, empty slices and unequal lengths, preserves the binary-search registers, and uses logarithmically many parse comparisons and at most two raw-symbol lookups.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, lexicographic comparisons of the two literal sides of anchored keys.

import Definitions.hex_7a.hex_94.Def_DynApproxIdx_Main_NativePersistentLCS
import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE
import Definitions.hex_3d.hex_24.Def_DynApproxIdx_Main_NativeLetterIngress
import Definitions.hex_44.hex_2b.Def_DynApproxIdx_Main_NativeTerminalBisect
namespace DynApproxIdx.Main.NativeAnchorKeyCompare
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
def oriented (back:Bool) (x:List ℕ) (p:ℕ):List ℕ:=if back then (x.take p).reverse else x.drop p
def ordinal (back:Bool) (p d:ℕ):=if back then p-d-1 else p+d
def ix (back:Bool) (p:Expr):Expr:=if back then p-reg 22-1 else p+reg 22
def field (j:ℕ):Expr:=.load (reg 31+.lit j)
def readRaw (back:Bool) (offset:ℕ) (start:Expr):=cmds [
  .set 38 (field offset),.set 39 (ix back start),.set 48 (field (offset+1)),NativeLetterIngress.rawOrdinal]
def decideLetters (back:Bool):=cmds [readRaw back 2 (reg 19),.set 7 (reg 46),readRaw back 4 (reg 20),
  .ifLt (reg 7) (reg 46) (.set 22 1) (.set 22 0)]
def finish (back strict:Bool):=Cmd.ifLt (reg 22) (field 0)
  (.ifLt (reg 22) (field 1) (decideLetters back) (.set 22 0)) (.set 22 (.lit (if strict then 0 else 1)))
def prefixCmp (back strict:Bool):=Cmd.seq (if back then NativePersistentLCS.program else NativePersistentLCE.program) (.seq (.set 23 (reg 22)) (finish back strict))
def testKey (strict:Bool) (p k:List ℕ):Bool:=match TerminalPrefixSearch.keyCmp p k with
  | .lt=>false | .gt=>true | .eq=> !strict
open NativeLetterIngress SignatureArena NumericParsePass NativeNumericFormation NativeOrderedLookup
structure Document where
  word : List ℕ
  root : ℕ
  inverseBase : ℕ
  radix : ℕ
  top : ℕ
  height : ℕ
  names : List ParseSymbol
def Source (R q:ℕ) (d:Document) (m:ℕ→ℕ):Prop :=
  d.root<R ∧ 128 ≤ d.inverseBase ∧ d.inverseBase+d.names.length ≤ q ∧ d.top ≤ q ∧ d.word.length<R ∧
  (∀x∈d.word,x<R) ∧ inverseAt d.inverseBase m d.names ∧ (d.word≠[] → ∃t:Bin,
    depth t ≤ d.height ∧ spells d.names (t.raw.entries.map Prod.snd) (d.word.map ParseSymbol.letter) ∧ placed d.radix R d.top m d.root t)
def Header (p x y:ℕ) (a b:Document) (m:ℕ→ℕ):Prop :=
  m (p+0)=x ∧ m (p+1)=y ∧ m (p+2)=a.root ∧ m (p+3)=a.inverseBase ∧ m (p+4)=b.root ∧ m (p+5)=b.inverseBase
def endpoint (back:Bool) (z p n:ℕ):Prop := if back then n ≤ p ∧ p ≤ z else p+n ≤ z
end DynApproxIdx.Main.NativeAnchorKeyCompare


