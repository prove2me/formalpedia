-- Prove2me | Definitions.hex_77.hex_f9.Def_DynApproxIdx_Main_StaticRankDescent
-- name    : DynApproxIdx_Main_StaticRankDescent
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:32:53.408575+00:00
-- url     : https://prove2.me/theorems/77f9db6e-29e6-5dc2-9a74-46207ac5b72b
-- title:
--   Rank tree serialization and native descent program
-- statement:
--   Five-word records for weighted rank trees, a 17-instruction native seek loop, its exact memory footprint, and a contract preserving both streams and all cells outside five working registers at every step.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_c2.hex_31.Def_DynApproxIdx_Main_StaticIntervalMachine
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

def protectedCell (j : ℕ) : Prop := j ≠ 1 ∧ j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 9 ∧ j ≠ 10

def Stable (x y : Config w) : Prop :=
  y.input = x.input ∧ y.output = x.output ∧ ∀ j, protectedCell j → y.mem j = x.mem j

def Moves (P : OracleProgram) (corpus : Corpus) (x y : Config w) : Prop :=
  step P corpus x = y ∧ ¬Completed P x ∧ Stable x y

def Reaches (P : OracleProgram) (corpus : Corpus) (x : Config w)
    (budget : ℕ) (post : Config w → Prop) : Prop :=
  ∃ t ≤ budget, Silent P corpus x t ∧
    (∀ j ≤ t, Stable x (run P corpus x j)) ∧ post (run P corpus x t)

variable {P : OracleProgram} {corpus : Corpus} {x y : Config w} {budget : ℕ} {post : Config w → Prop}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

def loop (b exit : ℕ) : List Instr :=
  [ .load 3 1, .bltz 3 (b+6), .sub 4 2 3, .bltz 4 (b+11),
    .sub 4 3 2, .bltz 4 (b+14),
    .add 4 1 5, .load 9 4, .add 4 1 6, .load 10 4, .jmp exit,
    .add 4 1 7, .load 1 4, .jmp b,
    .add 4 1 8, .load 1 4, .jmp b ]

def Ready (m : ℕ → BitVec w) (q : ℕ) (x : Config w) : Prop :=
  (x.mem 2).toNat = q ∧ (∀ d, 1 ≤ d → d ≤ 4 → (x.mem (4+d)).toNat = d) ∧
  ∀ j ≥ 128, x.mem j = m j

def Goal (exit start count : ℕ) (x : Config w) : Prop :=
  x.pc = exit ∧ (x.mem 9).toNat = start ∧ (x.mem 10).toNat = count

variable {P : OracleProgram} {b exit : ℕ} {x : Config w}
variable {m : ℕ → BitVec w} {q p : ℕ}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

def ContinueAt (P : OracleProgram) (corpus : Corpus) (b q p : ℕ) (m : ℕ → BitVec w)
    (n : ℕ) (post : Config w → Prop) :=
  ∀ z, z.pc = b → Ready m q z → (z.mem 1).toNat = p → Reaches P corpus z n post

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

def Represents (m : ℕ → BitVec w) (p off : ℕ) : Ranked → Prop
  | .empty => 128 ≤ p ∧ p+4 < 2^w ∧ (m p).msb = true ∧
      (m (p+1)).toNat = off ∧ (m (p+2)).toNat = 0
  | .node a l i c => 128 ≤ p ∧ p+4 < 2^w ∧ (m p).toNat = i.1 ∧ i.1 < 2^(w-1) ∧
      (m (p+1)).toNat = off+l ∧ (m (p+2)).toNat = i.2 ∧
      Represents m (m (p+3)).toNat off a ∧ Represents m (m (p+4)).toNat (off+l+i.2) c

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

def slots : Ranked → ℕ
  | .empty => 5
  | .node a _ _ c => 5 + slots a + slots c

def image (w p off : ℕ) : Ranked → List ℕ
  | .empty => [2^(w-1),off,0,0,0]
  | .node a l i c =>
    [i.1,off+l,i.2,p+5,p+5+slots a] ++ image w (p+5) off a ++
      image w (p+5+slots a) (off+l+i.2) c

def Tape (m : ℕ → BitVec w) (p : ℕ) (xs : List ℕ) :=
  ∀ i (hi : i < xs.length), (m (p+i)).toNat = xs[i]

def SmallKeys (w : ℕ) : Ranked → Prop
  | .empty => True
  | .node a _ i c => i.1 < 2^(w-1) ∧ SmallKeys w a ∧ SmallKeys w c

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
open WeightedGroups

def install (m : ℕ → BitVec w) (p : ℕ) (xs : List ℕ) (j : ℕ) : BitVec w :=
  if p ≤ j then
    if h : j-p < xs.length then BitVec.ofNat w xs[j-p] else m j
  else m j

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
open WeightedGroups

def treeOf (xs : List Item) : Tree := build ((Nat.log 2 (mass xs)+1)) xs

def tapeOf (w p off : ℕ) (xs : List Item) := image w p off (annotate (treeOf xs))

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM


