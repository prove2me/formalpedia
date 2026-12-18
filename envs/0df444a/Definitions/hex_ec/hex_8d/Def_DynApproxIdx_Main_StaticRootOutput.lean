-- Prove2me | Definitions.hex_ec.hex_8d.Def_DynApproxIdx_Main_StaticRootOutput
-- name    : DynApproxIdx_Main_StaticRootOutput
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:53:54.05632+00:00
-- url     : https://prove2.me/theorems/ec8d135a-da05-504d-8a3d-cf1d952a2bf4
-- title:
--   Native pattern-handle entry to the root rank traversal
-- statement:
--   Oracle instructions for pattern length and longest common extension, initialization of constants, clipping to a reference prefix and the composite root direct-answer program.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_d3.hex_94.Def_DynApproxIdx_Main_StaticDirectOutput
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence

def initCode (b : ℕ) : OracleProgram :=
  [.word (.one 5), .word (.add 6 5 5), .word (.add 7 6 5), .word (.add 8 7 5),
   .word (.sub 16 1 1), .length 11 13, .lce 2 14 16 13 16, .word (.sub 4 15 2),
   .word (.bltz 4 (b+10)), .word (.jmp (b+11)), .word (.add 2 15 16)]

def placed (P : OracleProgram) (b : ℕ) (code : OracleProgram) :=
  ∀ i (hi : i < code.length), P[b+i]? = some code[i]

def avoids (d i : ℕ) := i ≠ d

variable {P : OracleProgram} {x : Config w} {b : ℕ} {d i j : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence

def keepOrig (i : ℕ) := i = 1 ∨ 12 ≤ i ∧ i ≤ 15 ∨ 17 ≤ i

def initKeep (i : ℕ) := i < 5 ∨ 8 < i

def hasConst (x : Config w) := ∀ d, 1 ≤ d → d ≤ 4 → (x.mem (4+d)).toNat = d

variable {P : OracleProgram} {x : Config w} {b : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence

variable {P : OracleProgram} {x y : Config w} {b : ℕ}

def keepCut (i : ℕ) := keepOrig i ∨ 5 ≤ i ∧ i ≤ 8 ∨ i = 11

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence

variable {P : OracleProgram} {x : Config w} {b : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence
open ErrataBuckets

variable {P : OracleProgram} {x : Config w} {b : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence
open ErrataBuckets
open WeightedGroups S2

def rootCode (b exit : ℕ) : OracleProgram :=
  initCode b ++ (directCode (b+11) exit).map Instruction.word

def rootKeep (i : ℕ) := 12 ≤ i ∧ i ≠ 16

variable {P : OracleProgram} {x : Config w} {p b exit : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM


