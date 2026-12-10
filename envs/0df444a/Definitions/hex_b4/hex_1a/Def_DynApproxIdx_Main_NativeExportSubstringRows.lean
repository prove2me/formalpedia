-- Prove2me | Definitions.hex_b4.hex_1a.Def_DynApproxIdx_Main_NativeExportSubstringRows
-- name    : DynApproxIdx_Main_NativeExportSubstringRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:41:25.391958+00:00
-- url     : https://prove2.me/theorems/b41a44f8-0cda-5b6c-ac8a-d7098c3d439c
-- title:
--   Export compact measured fringe rows for a substring's final run layer
-- statement:
--   The RAM projects each six-word descriptor of a final substring run pass to the arity and original-letter width of its child. The resulting two-word row array is exactly the representation consumed by the persistent row assembly and edge enumerator. The cost is five steps per output run plus one, including empty buffers, regardless of spelling length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Final run layer of substring views and clipped-edge coordinate extraction.

import Definitions.hex_f5.hex_05.Def_DynApproxIdx_Main_NativeSubstringArmExecution
import Definitions.hex_b7.hex_e1.Def_DynApproxIdx_Main_NativeAnchorFringeAssembly

namespace DynApproxIdx.Main.NativeExportSubstringRows
open NativeSubstringArmExecution NativeSubstringCompression NativeNumericFormation NumericParsePass NativeNumericBatch
open SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def resultRows (a : Invocation) := NativeAnchorFringeAssembly.pack (a.target.map SubstringFringeView.decode)
def copyRow := Cmd.seq (emitFields 35 0 [cell 30 2,cell 30 3]) (.seq (.set 30 (reg 30+6)) (.set 35 (reg 35+2)))
def program := Cmd.whileLt (reg 30) (reg 29) copyRow
def Source (m : ℕ→ℕ) (p : ℕ) : List IndexedAnchorRows.NumericRow → Prop
 | []=>True
 | (n,w)::xs=>m (p+2)=n ∧ m (p+3)=w ∧ Source m (p+6) xs
def Emits (R src dst : ℕ) (xs : List IndexedAnchorRows.NumericRow) (s : NatState) :=
  ∃ d : NatState,BEval R program s (5*xs.length+1) d ∧ d.mem 30=src+6*xs.length ∧ d.mem 35=dst+2*xs.length ∧
    NativeAnchorFringeAssembly.table dst xs d.mem ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀i,i≠30 → i≠35 → (i<dst ∨ dst+2*xs.length ≤ i) → d.mem i=s.mem i

def ExportSpec : Prop :=
  (∀ (R src dst : ℕ) (xs : List IndexedAnchorRows.NumericRow) (s : NatState),128 ≤ src → src+6*xs.length≤dst → dst+2*xs.length<R →
    (∀p∈xs,p.1<R ∧ p.2<R) → Source s.mem src xs → s.mem 30=src → s.mem 29=src+6*xs.length → s.mem 35=dst → Emits R src dst xs s) ∧
  program.room ∧
  ∀ (R src dst : ℕ) (a : Invocation) (old s : NatState),a.ready R old → a.job.mode=Pass.runs →
    128 ≤ src → src+6*a.job.rows.length≤dst → dst+2*a.job.rows.length<R →
    wordsAt s.mem src (named a.job.w a.job.t a.job.rows) → s.mem 30=src → s.mem 29=src+6*a.job.rows.length → s.mem 35=dst →
    (resultRows a).length=a.job.rows.length ∧ Emits R src dst (resultRows a) s
end DynApproxIdx.Main.NativeExportSubstringRows


