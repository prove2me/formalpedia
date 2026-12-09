-- Prove2me | Definitions.hex_44.hex_ca.Def_DynApproxIdx_Main_FragmentLevel
-- name    : DynApproxIdx_Main_FragmentLevel
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:29:45.105753+00:00
-- url     : https://prove2.me/theorems/44ca48fa-1035-5827-9af6-51eb5e6f8ce8
-- title:
--   Intrinsic level of the canonical cover of a fragment
-- statement:
--   The next retained fragment consists of the compressed interior after deterministic clipping. Its intrinsic relative top level counts the consecutive passes through which a nonempty interior survives.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, Fact 5.2, original lines 807–810, and Section 7, Lemma 7.14, lines 1478–1483. Monotonicity of the actual maximum canonical-cover level used by the partition oracle.

import Definitions.hex_35.hex_93.Def_DynApproxIdx_Main_FragmentCover

namespace DynApproxIdx.Main

def retainedFragment (op : FragmentPass) (s : List ParseSymbol) :=
  op.apply (fragmentCut op s).middle

/-- Intrinsic top level, measured from the initial layer, of the context-
independent cover. Empty fragments and fragments resolved immediately have
relative level zero. -/
def fragmentLevel (s : List ParseSymbol) : List FragmentPass → ℕ
  | [] => 0
  | op::ops => if retainedFragment op s=[] then 0 else
      1+fragmentLevel (retainedFragment op s) ops

end DynApproxIdx.Main


