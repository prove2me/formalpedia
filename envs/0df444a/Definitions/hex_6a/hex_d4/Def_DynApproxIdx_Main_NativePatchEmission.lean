-- Prove2me | Definitions.hex_6a.hex_d4.Def_DynApproxIdx_Main_NativePatchEmission
-- name    : DynApproxIdx_Main_NativePatchEmission
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:26:24.203344+00:00
-- url     : https://prove2.me/theorems/6ad4d330-048a-55ff-a775-3c703b209448
-- title:
--   Physical emission of locally changed parse parents with compressed external runs
-- statement:
--   The physical routine takes a changed token fragment and its two optional neighboring descriptors. It writes the exact locally changed sequence specified by LocalParseSplice.emit, together with a canonical integer handle and the raw spelling width of each emitted parent. Work and permanent arena allocation are charged to the changed fragment and at most two representative tokens, regardless of either external run arity. The result includes a genuine physical trace on every coin stream, the preserved tapes, its updated persistent name dictionary, exact scratch range, and live-cell control at every prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, word-RAM implementation of bounded local recompression patches.

import Definitions.hex_e6.hex_bb.Def_DynApproxIdx_Main_NativeRunBoundaries
import Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice

namespace DynApproxIdx.Main.NativePatchEmission
open OrderedNameTable MeasuredSequence NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass NativeRunBoundaries
open SignatureArena RangeTree.RAM DynBrooks
open RangeTree.RAM.Expr (reg)

def logical (mode : Pass) (a b : Edge) (xs : List ℕ) := match mode with | .runs => expanded a b xs | .pairs => narrow a b xs
def op (mode : Pass) (S : Finset ParseSymbol) := match mode with | .runs => FragmentPass.runs | .pairs => FragmentPass.half S
def edgeMatches (L : List ParseSymbol) : Edge → Option FragmentRow → Prop
  | none,none => True
  | some (id,e),some (x,n) => L[id]?=some x ∧ n=e+1
  | _,_ => False

def runPatch := Cmd.seq (NativeNumericFormation.program .runs) (.seq fix (.seq (.set 61 (reg 59)) fill))
def program : Pass → Cmd | .runs => runPatch | .pairs => NativeInternedParsePass.program .pairs
def Input (R B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge) (xs : List ℕ) (t : Table) (s : NatState) :=
  Before R B top src last w side (narrow a b xs) t s ∧
  (mode=Pass.runs → (expanded a b xs).length<B ∧ NativeNumericFormation.mass w (expanded a b xs)<R ∧
    s.mem 62=extra a ∧ s.mem 63=extra b)

def NativePatchEmissionSpec : Prop :=
  (∀ (R B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge) (xs : List ℕ) (t : Table) (s : NatState),
    let n:=(narrow a b xs).length
    let N:=count t+n
    Input R B top src last w side mode a b xs t s → valid t →
    ∃ (cost words : ℕ) (d : NatState),cost≤work N n+7 ∧ words≤wordCharge N*n ∧ BEval R (program mode) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ After R B top last w side mode (logical mode a b xs) t words d ∧
      valid (pack t (items mode side (logical mode a b xs))).2 ∧
      ∀j,j∉registers → (j<top ∨ top+words≤j) → (j<d.mem 61 ∨ last≤j) → d.mem j=s.mem j) ∧ ∀ mode,(program mode).room

/-- External runs are held as one identifier and one multiplicity at each end.
The physical work bound counts the changed middle and these two optional
representatives, independently of those multiplicities. -/
def RawPatchEmissionSpec : Prop :=
  ∀ (σ bits B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge) (xs : List ℕ) (t : Table)
    (L ss : List ParseSymbol) (left right : Option FragmentRow) (S : Finset ParseSymbol) (P : Program) (ω : ℕ → BitVec bits) (pc : ℕ) (c : Config bits),
    let cmd:=program mode
    (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ bits → c.pc=pc → At P pc (cmd.emit.code pc) →
    Input (cap σ) B top src last w side mode a b xs t (observe c) → models t L → spells L xs ss →
    edgeMatches L a left → edgeMatches L b right → (∀ i z,L[i]?=some z → w i=z.spell.length) →
    (mode=Pass.pairs → ∀ i z,L[i]?=some z → (side i=true ↔ z∈S)) →
    let rows:=items mode side (logical mode a b xs)
    let n:=(narrow a b xs).length
    let N:=count t+n
    ∃ (steps words : ℕ) (L' : List ParseSymbol),steps≤(cmd.emit.size+2)*(work N n+7) ∧ words≤wordCharge N*n ∧
      let out:=run P ω c steps
      out.pc=pc+cmd.emit.size ∧ After (cap σ) B top last w side mode (logical mode a b xs) t words (observe out) ∧
      L <+: L' ∧ models (pack t rows).2 L' ∧ spells L' (pack t rows).1 (LocalParseSplice.emit (op mode S) left right ss) ∧
      L'.length≤L.length+n ∧ spans w rows (LocalParseSplice.emit (op mode S) left right ss) ∧ out.input=c.input ∧ out.output=c.output ∧
      (∀ j,Outside 64 j → j∉registers → (j<top ∨ top+words≤j) → (j<(out.mem 61).toNat ∨ last≤j) → out.mem j=c.mem j) ∧
      (∀ j,j<steps → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc<pc+cmd.emit.size ∧ ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ steps, (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j)≤usedCells c+j

end DynApproxIdx.Main.NativePatchEmission


