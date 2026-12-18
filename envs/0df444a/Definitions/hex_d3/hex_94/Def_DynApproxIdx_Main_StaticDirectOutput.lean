-- Prove2me | Definitions.hex_d3.hex_94.Def_DynApproxIdx_Main_StaticDirectOutput
-- name    : DynApproxIdx_Main_StaticDirectOutput
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:40:45.120764+00:00
-- url     : https://prove2.me/theorems/d394ffea-06ea-5088-a72f-c79ec7b09cd8
-- title:
--   Direct LCP interval writer for the static errata traversal
-- statement:
--   Native rank descent followed by conditional emission of the two direct answers at the current state. A framed execution relation records the appended output and preserves protected cells at every tick.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_77.hex_f9.Def_DynApproxIdx_Main_StaticRankDescent
import Definitions.hex_dc.hex_63.Def_DynApproxIdx_Main_StaticFastLayout
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

def Sends (P : OracleProgram) (corpus : Corpus) (keep : ℕ → Prop)
    (x y : Config w) (n : ℕ) (msg : List ℕ) : Prop :=
  ∃ t ≤ n, run P corpus x t = y ∧ Silent P corpus x t ∧
    (∀ j ≤ t, let z := run P corpus x j
              z.input = x.input ∧ ∀ i, keep i → z.mem i = x.mem i) ∧
    y.output = x.output ++ msg

variable {P : OracleProgram} {corpus : Corpus} {K T : ℕ → Prop} {x y z : Config w}
variable {n l : ℕ} {a c : List ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

def pairCode (b exit lo hi : ℕ) : List Instr :=
  [ .sub 4 lo hi, .bltz 4 (b+3), .jmp exit, .sub 4 hi 5,
    .write lo, .write 4, .jmp exit ]

def keepPair (i : ℕ) := i ≠ 4

variable {P : OracleProgram} {corpus : Corpus} {x y : Config w}
variable {b exit lo hi : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

variable {P : OracleProgram} {x : Config w} {b exit lo hi : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

def writeCode (b exit : ℕ) : List Instr :=
  [ .sub 4 2 11, .bltz 4 exit, .add 3 9 10 ] ++
    pairCode (b+3) (b+10) 9 3 ++ pairCode (b+10) exit 3 12

variable {P : OracleProgram} {x : Config w} {b exit : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

variable {P : OracleProgram} {x : Config w} {b exit : ℕ}

def directRanges (q len start count endPos : ℕ) :=
  if q = len then intervals start count ++ intervals (start+count) (endPos-(start+count))
  else []

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open WeightedGroups ErrataBuckets ErrataDivergence S2

def directCode (b exit : ℕ) := loop b (b+17) ++ writeCode (b+17) exit

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open WeightedGroups ErrataBuckets ErrataDivergence S2
variable {P : OracleProgram} {x : Config w} {b p exit : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM


