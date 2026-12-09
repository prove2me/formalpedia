-- Prove2me | Definitions.hex_5e.hex_ab.Def_DynApproxIdx_Main_NativeCatalogSlice
-- name    : DynApproxIdx_Main_NativeCatalogSlice
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T22:01:23.027949+00:00
-- url     : https://prove2.me/theorems/5eab9e76-d864-5c37-950c-68cdb9ffb5f8
-- title:
--   Physical descriptors and calling convention for an edited terminal key
-- statement:
--   A constant native fragment reads two immutable six-word slice descriptors, advances each by its consumed length in the proper direction, and installs the remaining lengths, comparison roots, parse directories, tag words and inverse alphabet tables. It preserves all heap outside a six-word caller area and all external input and output.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading the immutable slice views of terminal keys.

import Definitions.hex_e0.hex_b9.Def_DynApproxIdx_Main_NativeAnchorKeyCompare
namespace DynApproxIdx.Main.NativeCatalogSlice
open RangeTree.RAM NativeAnchorKeyCompare
open RangeTree.RAM.Expr (reg)
structure Slice where
  doc:Document
  directory:ℕ
  tag:ℕ
  start:ℕ
  size:ℕ
def words (s:Slice):List ℕ:=[s.directory,s.tag,s.doc.root,s.doc.inverseBase,s.start,s.size]
def atSlice (m:ℕ→ℕ) (p:ℕ) (s:Slice):Prop:=∀j (h:j<6),m (p+j)=(words s)[j]'(by simpa [words] using h)
def atWord (r j:ℕ):Expr:=.load (reg r+.lit j)
def addr (r j:ℕ):Expr:=reg r+.lit j
def coord (back:Bool) (root skip:Expr):Expr:=if back then root-skip else root+skip
def position (back:Bool) (a i:ℕ):=if back then a-i else a+i
/-- The selected descriptors are in 26 and 30, the already-consumed offsets
are in 24 and 25. Register 31 holds a six-word caller-owned work area. -/
def loadPair (back:Bool):=cmds [
  .set 16 (atWord 26 0),.set 17 (atWord 30 0),.set 42 (atWord 26 1),.set 59 (atWord 30 1),
  .set 19 (coord back (atWord 26 4) (reg 24)),.set 20 (coord back (atWord 30 4) (reg 25)),
  .set 4 (atWord 26 5-reg 24),.set 5 (atWord 30 5-reg 25),.set 21 (.bin .min (reg 4) (reg 5)),
  .store (addr 31 0) (reg 4),.store (addr 31 1) (reg 5),.store (addr 31 2) (atWord 26 2),
  .store (addr 31 3) (atWord 26 3),.store (addr 31 4) (atWord 30 2),.store (addr 31 5) (atWord 30 3)]
def scratch:Finset ℕ:={4,5,16,17,19,20,21,42,59}
def view (back:Bool) (a:Slice):=(oriented back a.doc.word a.start).take a.size
end DynApproxIdx.Main.NativeCatalogSlice


