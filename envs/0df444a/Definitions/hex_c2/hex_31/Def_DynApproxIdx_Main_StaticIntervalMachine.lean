-- Prove2me | Definitions.hex_c2.hex_31.Def_DynApproxIdx_Main_StaticIntervalMachine
-- name    : DynApproxIdx_Main_StaticIntervalMachine
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T09:29:22.655672+00:00
-- url     : https://prove2.me/theorems/c2316935-6aa7-5899-b153-148a072e075c
-- title:
--   Native interval output and oracle query interface
-- statement:
--   Oracle machine register operations, memory layout, silent runs, interval encoding loop and the contract for a single query body.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_6e.hex_a5.Def_DynApproxIdx_Main_StaticIntervalLayout
set_option autoImplicit false
namespace DynApproxIdx.Main.MachineLemmas

open DynBrooks

variable {w : ℕ}

def IsStraight : Instr → Prop
  | .one _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .udiv _ _ _ | .umod _ _ _
  | .band _ _ _ | .bor _ _ _ | .bxor _ _ _ | .shl _ _ _ | .shr _ _ _
  | .load _ _ | .store _ _ => True
  | _ => False

def memStep (ins : Instr) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  match ins with
  | .one i => Function.update m i 1
  | .add i j k => Function.update m i (m j + m k)
  | .sub i j k => Function.update m i (m j - m k)
  | .mul i j k => Function.update m i (m j * m k)
  | .udiv i j k => Function.update m i (BitVec.udiv (m j) (m k))
  | .umod i j k => Function.update m i (BitVec.umod (m j) (m k))
  | .band i j k => Function.update m i (m j &&& m k)
  | .bor i j k => Function.update m i (m j ||| m k)
  | .bxor i j k => Function.update m i (m j ^^^ m k)
  | .shl i j k => Function.update m i (m j <<< (m k).toNat)
  | .shr i j k => Function.update m i (m j >>> (m k).toNat)
  | .load i j => Function.update m i (m (m j).toNat)
  | .store i j => Function.update m (m i).toNat (m j)
  | _ => m

def memRun (L : List Instr) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  L.foldl (fun m i => memStep i m) m

def At (P : Program) (base : ℕ) (L : List Instr) : Prop :=
  ∀ i (h : i < L.length), P[base + i]? = some L[i]

def Val (m : ℕ → BitVec w) (a n : ℕ) : Prop := (m a).toNat = n

def reloc (base : ℕ) : Instr → Instr
  | .bltz i dst => .bltz i (base + dst)
  | .jmp dst => .jmp (base + dst)
  | instr => instr

end DynApproxIdx.Main.MachineLemmas
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynBrooks (Config Instr feed)
open DynApproxIdx.Main.ErrataDivergence (Word lcp)

section Machine

variable {w : ℕ}

def IsWordAt (P : OracleProgram) (n : ℕ) : Prop := ∃ i, P[n]? = some (.word i)

def Frame (x y : Config w) (W : Set ℕ) : Prop := ∀ j, j ∉ W → y.mem j = x.mem j

def NoRead (P : OracleProgram) (n : ℕ) : Prop := ∀ r, P[n]? ≠ some (.word (.read r))

def Silent (P : OracleProgram) (corpus : Corpus) (x : Config w) (t : ℕ) : Prop :=
  ∀ j < t, ¬ Completed P (run P corpus x j)

end Machine

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynApproxIdx.Main.ErrataDivergence (Word lcp)

structure Layout where
  L : ℕ
  hdr : ℕ
  idx : ℕ
  scr : ℕ

namespace Layout

def tableLo : ℕ := 129
def tableHi (ly : Layout) : ℕ := 129 + ly.L
def hdrLo (ly : Layout) : ℕ := ly.tableHi
def hdrHi (ly : Layout) : ℕ := ly.hdrLo + ly.hdr
def idxLo (ly : Layout) : ℕ := ly.hdrHi
def idxHi (ly : Layout) : ℕ := ly.idxLo + ly.idx
def scrLo (ly : Layout) : ℕ := ly.idxHi
def scrHi (ly : Layout) : ℕ := ly.scrLo + ly.scr

def persistent (ly : Layout) : Set ℕ := Set.Ico 128 ly.idxHi

def scratch (ly : Layout) : Set ℕ := Set.Ico ly.scrLo ly.scrHi

def Fits (ly : Layout) (w : ℕ) : Prop := ly.scrHi < 2^w

end Layout

inductive HdrField
  | scale      
  | threshold  
  | mode       
  | dbSize     
  | refHandle  
  | refLen     
  | idxBase    
  | idxSize
  | scrBase    
  | scrSize
  deriving DecidableEq

def HdrField.off : HdrField → ℕ
  | .scale => 0 | .threshold => 1 | .mode => 2 | .dbSize => 3 | .refHandle => 4
  | .refLen => 5 | .idxBase => 6 | .idxSize => 7 | .scrBase => 8 | .scrSize => 9

def hdrSize : ℕ := 10

def Layout.cell (ly : Layout) (f : HdrField) : ℕ := ly.hdrLo + f.off

def refWord (corpus : Corpus) (hr len : ℕ) : Word := (wordAt corpus hr).take len

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.MajorityReference
open DynApproxIdx.Main.ErrataDivergence (Word lcp)

end DynApproxIdx.Main.MajorityReference

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynBrooks (Config Instr feed)
open DynApproxIdx.Main.ErrataDivergence (Word lcp)

section Assembly

variable {w : ℕ}

def BodySpec (r : Word) (P : OracleProgram) (corpus : Corpus) (db : Dictionary) (k : ℕ)
    (edit : Bool) (ready : Config w) (R hreg : ℕ) (S B : ℝ) : Prop :=
  ∀ h < corpus.size, ∀ x1 : Config w, x1.pc = R + 1 → x1.input = [] →
    (x1.mem hreg).toNat = h → (∀ j ≥ 128, x1.mem j = ready.mem j) →
    ∃ t ranges, Silent P corpus x1 t ∧ (((t + 1 : ℕ) : ℝ) ≤ B) ∧ ((ranges.length : ℝ) ≤ B) ∧
      (∀ j ≤ t, LeReal (usedCells (run P corpus x1 j)) S) ∧
      (run P corpus x1 t).pc = R ∧ (run P corpus x1 t).input = [] ∧
      (run P corpus x1 t).output = x1.output ++ encode ranges ∧
      (∀ j ≥ 128, (run P corpus x1 t).mem j = ready.mem j) ∧
      LayerOutput edit k r (wordAt corpus h) corpus db (terminalTable ready) ranges

end Assembly

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynBrooks (Config Instr feed)
open PairedStaticRectangles (Interval selected select In)

section Emit

variable {w : ℕ}

def s4b_decode : List ℕ → List Interval
  | a :: b :: rest => (a, b) :: s4b_decode rest
  | _ => []

def s4b_ArrayAt (m : ℕ → BitVec w) (a : ℕ) (rs : List Interval) : Prop :=
  ∀ i (hi : i < rs.length),
    (m (a + 2 * i)).toNat = (rs[i]).1 ∧ (m (a + 2 * i + 1)).toNat = (rs[i]).2

def s4b_readArray (m : ℕ → BitVec w) (a n : ℕ) : List Interval :=
  (List.range n).map fun i => ((m (a + 2 * i)).toNat, (m (a + 2 * i + 1)).toNat)

def s4b_loop (b exit : ℕ) : List Instruction :=
  [ .word (.sub 3 1 2),        
    .word (.bltz 3 (b + 3)),   
    .word (.jmp exit),         
    .word (.load 4 1),         
    .word (.add 6 1 7),        
    .word (.load 5 6),         
    .word (.write 4),          
    .word (.write 5),          
    .word (.add 1 1 8),        
    .word (.jmp b) ]           

def s4b_At (P : OracleProgram) (b exit : ℕ) : Prop :=
  ∀ i (hi : i < (s4b_loop b exit).length), P[b + i]? = some ((s4b_loop b exit)[i])

end Emit

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynBrooks (Config Instr feed)

section Wire

variable {w : ℕ}

def s4b_AtO (P : OracleProgram) (base : ℕ) (L : List Instr) : Prop :=
  ∀ i (h : i < L.length), P[base + i]? = some (.word (L[i]))

end Wire

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open PairedStaticRectangles (Interval selected select In)
open DynApproxIdx.Main.ErrataDivergence (Word)

section Decode

variable {w : ℕ}

def s4b_hits (labels : List ℕ) (id : ℕ) (q : Interval) : ℕ :=
  ((List.range labels.length).filter fun j => decide (In q j ∧ labels[j]? = some id)).length

end Decode

end DynApproxIdx.Main.StaticErrataOracleIndex.Native


