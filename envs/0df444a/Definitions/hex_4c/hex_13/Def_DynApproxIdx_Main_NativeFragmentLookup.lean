-- Prove2me | Definitions.hex_4c.hex_13.Def_DynApproxIdx_Main_NativeFragmentLookup
-- name    : DynApproxIdx_Main_NativeFragmentLookup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:16:07.10143+00:00
-- url     : https://prove2.me/theorems/4c13d5fe-bdc0-5621-8738-8fc479319ada
-- title:
--   Native fragment-level routine and physical endpoint tables
-- statement:
--   A concrete relocatable 17-instruction native routine for a fragment-level query, with its precise physical memory representation for the preprocessed endpoint tables and the calling convention.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 7, Lemma 7.14: evaluating a pattern fragment level for the balanced range decomposition on a word RAM. The exact instruction listing and intermediate-state execution bound are supplied here.

import Definitions.hex_26.hex_02.Def_DynApproxIdx_Main_FragmentOracleIndex
import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine

namespace DynApproxIdx.Main

/-- The pattern query's intrinsic-level callback. Registers at `reg+0,1` hold
endpoints; `+2` is the row stride, `+3` the lower table base and `+4` the
remaining layer count. Register `+5` returns the level. Registers `+6,7` are
scratch. All jumps are relocated to the supplied entry and continuation. -/
def fragmentLookupProgram (reg entry done : ℕ) : DynBrooks.Program :=
  [.one (reg+6), .sub (reg+5) (reg+6) (reg+6),
   .sub (reg+7) (reg+4) (reg+6), .bltz (reg+7) done,
   .add (reg+7) (reg+3) (reg+0), .load (reg+0) (reg+7),
   .add (reg+7) (reg+3) (reg+2), .add (reg+7) (reg+7) (reg+1), .load (reg+1) (reg+7),
   .sub (reg+7) (reg+0) (reg+1), .bltz (reg+7) (entry+12), .jmp done,
   .add (reg+5) (reg+5) (reg+6), .sub (reg+4) (reg+4) (reg+6),
   .add (reg+3) (reg+3) (reg+2), .add (reg+3) (reg+3) (reg+2), .jmp (entry+2)]

/-- Padded pairs of consecutive lower/upper endpoint arrays in RAM. Only
`stride` cells per array are addressed by the callback. -/
def FragmentOracleStored {w : ℕ} (M : ℕ → BitVec w) (stride base : ℕ) :
    List FragmentOracleRow → Prop
  | [] => True
  | row::rows => (∀ i < stride,
      M (base+i)=BitVec.ofNat w ((row.lower[i]?).getD 0) ∧
      M (base+stride+i)=BitVec.ofNat w ((row.upper[i]?).getD 0)) ∧
    FragmentOracleStored M stride (base+stride+stride) rows

end DynApproxIdx.Main


