-- Prove2me | Definitions.hex_90.hex_62.Def_DynApproxIdx_Main_RelocatableWindow
-- name    : DynApproxIdx_Main_RelocatableWindow
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-15T23:35:00.776553+00:00
-- url     : https://prove2.me/theorems/9062ae1b-6794-5a24-8088-2dc77dcd9ac3
-- title:
--   Physical short-window matching on two measured sequences with a shared vocabulary
-- statement:
--   The pattern and text are stored as sequences of measured trees in separate directories. Each uses the same vocabulary and the same sequence of parsing passes. Their addresses, terminal locations and the workspace address are parameters. The residual short-window regime is $k<m$ and $n\le m+3k$. The program chooses one or all reporting before running the window matcher and emitting the buffered answer. Its three obligations capture physical execution, construction of the paired directory with bounded depths, and absorption of the matching cost into the fixed-scale bounds.
-- source:
--   Short-window branch for DynApproxIdx.Main.private_index_service (https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b) in Dynamic Approximate Text Indexing. Uses the mission's native_exact_short_window_reporting, native_emit_buffered_query_answer, native_command_link and measured sequence representations. The movable layout, pairing argument and cost analysis are auxiliary results for the reduction.

import Definitions.hex_a5.hex_92.Def_DynApproxIdx_Main_NativeEmitQueryBuffer
import Definitions.hex_83.hex_25.Def_DynApproxIdx_Main_IndexEntry

namespace DynApproxIdx.Main.RelocatableWindow
open DynBrooks RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLiteralSliceEqual (Directory Round)
open NativeApproximatePath (Anchor paths)
open NativeApproximateWindow (Args within)
open NativeEmitQueryBuffer (chosen)

/-- Choose how to report while register 51 is still available. The matcher
uses that register for its own work after the branch. -/
def branch (all : Bool) :=
  Cmd.seq NativeApproximateWindow.program (NativeEmitQueryBuffer.program all)
def program := Cmd.ifLt 0 (reg 51) (branch true) (branch false)

def work (m k : ℕ) (rows : List Round) (κ : QKind) :=
  NativeApproximateWindow.work m k rows κ + 3*(4*k+1) + 5

/-- Two directories in one memory with shared symbol names. Their bases
and the matcher's scratch base may all be chosen by the caller. -/
structure Input (R q da db ta tb k : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState) : Prop where
  low : 128 ≤ q
  high : q + 40 + (4*k+1) < R
  bounds : da < R ∧ db < R ∧ rows.length < R ∧ T.length < R ∧ paths (ShortWindow.canEdit κ) k < R
  shape : k < P.length ∧ T.length ≤ P.length + 3*k
  parse : Directory R q ta tb name inv s.mem da db (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rows
  anchor : Anchor s da db q ta tb rows.length (ShortWindow.canEdit κ)
  args : Args s k P.length 0 T.length
  mode : s.mem 51 = if reportingKind κ then 1 else 0

def Natural : Prop :=
  ∀ (R q da db ta tb k : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState),
    Input R q da db ta tb k name inv P T rows κ s →
    ∃ (n : ℕ) (u : NatState) (out : List ℕ),
      n ≤ work P.length k rows κ ∧ BEval R program s n u ∧
      AnswerOK k P T out κ ∧ u.input = s.input ∧ u.output = s.output ++ out ∧
      ∀ j, 128 ≤ j → within q k j → u.mem j = s.mem j

/-- A window matcher placed at any program counter, with an explicit
return jump to the caller’s operation boundary. -/
def Physical : Prop :=
  ∀ (sc w q da db ta tb k : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind)
    (R : Program) (η : ℕ → BitVec w) (pc entry : ℕ) (x : Config w),
    Input (cap sc) q da db ta tb k name inv P T rows κ (FixedScaleController.observe x) →
    8*(program.degree+1)*Nat.clog 2 (sc+3) ≤ w →
    x.input = [] → x.pc = pc → At R pc (program.emit.code pc) →
    R[pc+program.emit.size]? = some (.jmp entry) →
    ∃ (cost : ℕ) (out : List ℕ),
      cost ≤ (program.emit.size+2)*work P.length k rows κ + 1 ∧
      AnswerOK k P T out κ ∧ let y := run R η x cost
      y.pc = entry ∧ y.input = [] ∧ y.output = x.output ++ out ∧
      (∀ j, 128 ≤ j → within q k j → y.mem j = x.mem j) ∧
      (∀ i < cost, ¬IsCompleted R (run R η x i)) ∧
      ∀ i ≤ cost, (run R η x i).coinPos = x.coinPos ∧
        usedCells (run R η x i) ≤ usedCells x + i

end DynApproxIdx.Main.RelocatableWindow

namespace DynApproxIdx.Main.RelocatableWindow
open OrderedNameTable (Node Table orderOps)
open MeasuredSequence (Good Sound flatten)
open FixedScaleController (PassRow rowAt rowAddress)
open NativeLiteralSliceEqual (RowSource Terminal Names Side Round Directory topTag half)
open NativeContextRead (height word treeAt numeric)
open NativeFragmentEndpoint (depth words)
open NativeApproximatePath (paths Anchor)
open RangeTree.RAM (NatState)

def symbols (ops : ℕ → FragmentPass) (X : List ℕ) : ℕ → List ParseSymbol
  | 0 => X.map ParseSymbol.letter
  | j+1 => (ops j).apply (symbols ops X j)

def inverse (V : List ParseSymbol) (id : ℕ) := (V[id]?).getD (.letter 0)
def index (V : List ParseSymbol) (x : ParseSymbol) := V.idxOf x

/-- A single sequence of measured rows. Its names are positions in the shared
vocabulary V. The terminal need only hold the name of the final symbol. -/
structure Measured (R q d tag H : ℕ) (ops : ℕ → FragmentPass) (V : List ParseSymbol)
    (X : List ℕ) (m : ℕ → ℕ) : Prop where
  addresses : 128 ≤ d ∧ d+5*H ≤ q ∧ 128 ≤ tag ∧ tag < q
  raw : X.length < R
  row : ∀ j < H, ∃ (r : PassRow) (t : Table),
    rowAt m d j r ∧ r.source < R ∧ r.companion < R ∧
    r.population = (flatten t).length ∧ r.half = half (ops j) ∧
    Sound orderOps t ∧
    NumericParsePass.spells V ((flatten t).map Prod.snd) (symbols ops X j) ∧
    ∀ a ∈ t, treeAt R r.companion q (fun b => numeric (ops j) (index V) (word (inverse V) b))
      m r.source (SignatureArena.encode a)
  terminal : let top := symbols ops X H
    top.length ≤ 1 ∧ m tag = topTag (index V) top ∧ ∀ x ∈ top, x ∈ V

/-- Relocatable register interface with the text and pattern trees supplied
independently. No paired-directory or tree-depth hypothesis is needed. -/
structure Prepared (R q da db ta tb k H : ℕ) (ops : ℕ → FragmentPass) (V : List ParseSymbol)
    (P T : List ℕ) (κ : QKind) (s : NatState) : Prop where
  vocabulary : V.length < R
  pattern : Measured R q da ta H ops V P s.mem
  text : Measured R q db tb H ops V T s.mem
  scratch : q + 40 + (4*k+1) < R
  shape : k < P.length ∧ T.length ≤ P.length + 3*k
  anchor : Anchor s da db q ta tb H (ShortWindow.canEdit κ)
  args : NativeApproximateWindow.Args s k P.length 0 T.length
  mode : s.mem 51 = if reportingKind κ then 1 else 0

end DynApproxIdx.Main.RelocatableWindow

namespace DynApproxIdx.Main.RelocatableWindow
open NativeLiteralSliceEqual (Round)
open NativeApproximatePath (paths)
open NativeFragmentEndpoint (depth)
open RangeTree.RAM (NatState)

/-- Pairing the two measured sequences produces a directory with short trees. -/
def Pairing : Prop :=
  ∀ {R q da db ta tb k H s C : ℕ} {ops : ℕ → FragmentPass}
    {V : List ParseSymbol} {P T : List ℕ} {κ : QKind} {u : NatState}
    (_h : Prepared R q da db ta tb k H ops V P T κ u)
    (_hs : 1 ≤ s) (_hp : P.length ≤ 4*s) (_ht : T.length ≤ 4*s)
    (_hH : H ≤ C * Nat.clog 2 (s+1)) (_hpaths : paths (ShortWindow.canEdit κ) k < R),
    ∃ rs : List Round,
      Input R q da db ta tb k (index V) (inverse V) P T rs κ u ∧
      rs.length ≤ max 6 C * Nat.clog 2 (s+1) ∧
      ∀ r ∈ rs, depth r.a.tree ≤ max 6 C * Nat.clog 2 (s+1) ∧
        depth r.b.tree ≤ max 6 C * Nat.clog 2 (s+1)

/-- Absorb the compiled matcher after a preparation with the stated costs. -/
def Charge : Prop :=
  ∀ (A : ℝ) (C e : ℕ) (c : ℝ) (_hA : 0 < A) (_hc : 3 ≤ c),
    ∃ B : ℝ, A ≤ B ∧ ∀ (k s i : ℕ) (σ : List Op) (P : List ℕ) (κ : QKind)
      (rs : List NativeLiteralSliceEqual.Round) (t : ℕ),
      1 ≤ k → 2^k ≤ s → P.length ≤ 4*s → σ[i]? = some (.qry κ P) →
      rs.length ≤ C * Nat.clog 2 (s+1) →
      (∀ r ∈ rs, NativeFragmentEndpoint.depth r.a.tree ≤ C * Nat.clog 2 (s+1) ∧
        NativeFragmentEndpoint.depth r.b.tree ≤ C * Nat.clog 2 (s+1)) →
      t ≤ (RelocatableWindow.program.emit.size+2) *
        RelocatableWindow.work P.length k rs κ + 1 →
      let L := Real.logb 2 s
      let F := c^k * L^k / (k.factorial:ℝ)
      A*s*F*L^e + ((200+1024*s:ℕ):ℝ) + t ≤ B*s*F*L^(max e 5) ∧
      ∀ p : ℕ, (p:ℝ) ≤ A*(F+P.length)*L^e →
        ((p+t:ℕ):ℝ) ≤ B*(F+queryCharge k σ i)*L^(max e 5)

def Spec : Prop := Physical ∧ Pairing ∧ Charge

end DynApproxIdx.Main.RelocatableWindow


