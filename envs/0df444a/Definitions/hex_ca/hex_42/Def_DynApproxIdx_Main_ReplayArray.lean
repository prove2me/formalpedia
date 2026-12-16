-- Prove2me | Definitions.hex_ca.hex_42.Def_DynApproxIdx_Main_ReplayArray
-- name    : DynApproxIdx_Main_ReplayArray
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-15T23:09:54.462218+00:00
-- url     : https://prove2.me/theorems/ca42be89-cd91-572f-b922-f9e507854c01
-- title:
--   Reconstruction of a fixed-scale text from a chronological edit log
-- statement:
--   The recovery program is for a restricted sequence at scale $s$, with at most $4s$ operations. Store the edits in chronological order beginning at address $200+8s$, with three words per edit. A rejected query has already buffered its pattern starting at $161+4s$, has advanced its operation counter and has produced no output. Reconstruct the text by replaying the edits on a scratch array starting at $160$. The reduced addresses modulo $4s+1$ confine writes even without a loop invariant, and the reduction has no effect on a valid replay.
--
--   The recovery code then searches the reconstructed text, using a constant-size workspace after the pattern, and returns to the blocking read. A fast extension may transfer a rejected query to this code on an exceptional tape. It supplies the log, the buffered pattern and a representation robust to changes in the scratch interval. This separates guaranteed correctness on recovery from the fast-path time analysis.
-- source:
--   Auxiliary construction for DynApproxIdx.Main.small_threshold_window_handlers (https://prove2.me/theorems/b610f849-d264-5360-9451-ee1d9177a4e3) in the Dynamic Approximate Text Indexing mission. Uses the mission's FlatIndex and NativeRawSearch formalizations. The use of a chronological edit log and scratch reconstruction on an exceptional tape is a separate implementation choice for this proof.

import Definitions.hex_88.hex_e2.Def_DynApproxIdx_Main_FlatIndex

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.ReplayArray

open DynApproxIdx.Main.FixedScaleController (Initialized observe)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc overhead Result)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeGoodPathSupport (combined)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (AfterGate slotPc Reentry Step)

open DynApproxIdx.Main.FlatIndex (isQuery wrap nextPc)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory)
open DynApproxIdx.Main.NativeRestrictedTrace (OperationResult)

def addr (i : ℕ) : Expr := 160 + reg i % (4 * .load 129 + 1)
def right : Cmd := .whileLt (reg 45) (reg 5)
  (.seq (.store (addr 5) (.load (159 + reg 5))) (.set 5 (reg 5 - 1)))
def left : Cmd := .whileLt (reg 45 + 1) (reg 5)
  (.seq (.store (addr 45) (.load (161 + reg 45))) (.set 45 (reg 45 + 1)))
def insertCmd : Cmd := .seq right (.seq (.store (addr 45) (reg 46))
  (.store 131 (.load 131 + 1)))
def eraseCmd : Cmd := .seq left (.store 131 (.load 131 - 1))
def editCmd : Cmd := .ifLt (reg 4) 1 insertCmd eraseCmd

def EditSpec : Prop :=
  editCmd.room ∧ ∀ (R s p : ℕ) (T : List ℕ) (u : NatState) (o : Op),
    200 + 8*s < R → u.mem 129 = s → T.length ≤ 4*s →
    wordsAt u.mem 160 T → (∀ x ∈ T, x < R) →
    u.mem 131 = T.length → u.mem 5 = T.length → u.mem 45 = p →
    ((∃ x, o = .ins p x ∧ u.mem 4 = 0 ∧ u.mem 46 = x ∧ x < R ∧ p ≤ T.length) ∨
      (o = .del p ∧ u.mem 4 = 1 ∧ p < T.length)) →
    ∃ n v, n ≤ 3 * T.length + 4 ∧ BEval R editCmd u n v ∧
      v.input = u.input ∧ v.output = u.output ∧ v.mem 131 = (o.apply T).length ∧
      wordsAt v.mem 160 (o.apply T) ∧
      ∀ j, j ≠ 5 → j ≠ 45 → j ≠ 131 → (j < 160 ∨ 160 + T.length < j) → v.mem j = u.mem j

def recordBase (s : ℕ) := 200 + 8*s
def logAddr : Expr := 200 + 8 * .load 129 + 3 * reg 50
def replayItem : Cmd :=
  .seq (.set 4 (.load logAddr)) <| .seq (.set 45 (.load (logAddr+1))) <|
  .seq (.set 46 (.load (logAddr+2))) <| .seq (.set 5 (.load 131)) <|
  .seq editCmd (.set 50 (reg 50 + 1))
def replayLoop : Cmd := .whileLt (reg 50) (.load 141) replayItem
def replay : Cmd := .seq (.store 131 0) (.seq (.set 50 0) replayLoop)

def Record (s i : ℕ) (m : ℕ → ℕ) (o : Op) : Prop :=
  let b := recordBase s + 3*i
  match o with
  | .ins p x => m b = 0 ∧ m (b+1) = p ∧ m (b+2) = x
  | .del p => m b = 1 ∧ m (b+1) = p ∧ m (b+2) = 0
  | .qry _ _ => False

def Log (s : ℕ) (es : List Op) (m : ℕ → ℕ) : Prop :=
  m 129 = s ∧ m 141 = es.length ∧ ∀ i o, es[i]? = some o → Record s i m o

inductive History (R : ℕ) : List Op → List ℕ → Prop where
  | empty : History R [] []
  | ins {es T p x} : History R es T → p ≤ T.length → x < R →
      History R (es ++ [.ins p x]) ((Op.ins p x).apply T)
  | del {es T p} : History R es T → p < T.length →
      History R (es ++ [.del p]) ((Op.del p).apply T)

def ReplaySpec : Prop :=
  replay.room ∧ ∀ R s (es : List Op) (T : List ℕ) (u : NatState), 200+24*s < R → es.length ≤ 4*s →
    History R es T → Log s es u.mem →
    ∃ n v, BEval R replay u n v ∧ v.input = u.input ∧ v.output = u.output ∧
      v.mem 131 = T.length ∧ wordsAt v.mem 160 T ∧
      ∀ j, (j < 4 ∨ j = 6 ∨ j = 16 ∨ j = 17 ∨ j = 31 ∨ j = 37 ∨ j = 51 ∨
        (128 ≤ j ∧ j ≠ 131 ∧ (j < 160 ∨ 160 + 4*s + 1 ≤ j))) → v.mem j = u.mem j

def restore : Cmd := .seq replay (.set 4 (reg 51))
def searchPc (pc : ℕ) := pc + restore.emit.size

def recovery (entry pc : ℕ) : Program :=
  restore.emit.code pc ++ NativeRawSearch.program.emit.code (searchPc pc) ++ [.jmp entry]

def extend (entry : ℕ) (fast : ℕ → Program) (pc : ℕ) : Program :=
  fast pc ++ recovery entry (pc+(fast pc).length)

/-- A rejected query hands over the chronological edit log and a buffered
pattern. Only the reserved interval and registers may be overwritten.
The operation counter has already advanced. -/
def Pending {w : ℕ} (img : Image w) (s k i : ℕ) (σ : List Op) (P : List ℕ)
    (κ : QKind) (y : Config w) : Prop :=
  let m := (observe y).mem
  y.input = [] ∧ FixedScaleDispatch.Header y k (textAt σ (i+1)).length (i+1) ∧
  Log s (editHistory σ i) m ∧ wordsAt m (161+4*s) P ∧
  m 0 = k ∧ m 1 = P.length ∧ m 2 = (textAt σ i).length ∧
  m 16 = 161+4*s ∧ m 17 = 160 ∧ m 31 = (if ShortWindow.canEdit κ then 1 else 0) ∧
  m 37 = 161+4*s+P.length ∧ m 51 = (if reportingKind κ then 1 else 0) ∧
  ∀ b : ℕ → BitVec w,
    (∀ j, 128 ≤ j → (j < 160 ∨ 200+8*s ≤ j) → b j = y.mem j) →
    img (editHistory σ (i+1)) (textAt σ (i+1)) y.coinPos b

/-- An operation finishes normally or reaches the installed recovery program
on an exceptional query before emitting any output. -/
def Attempt {w : ℕ} (R : Program) (η : ℕ → BitVec w) (img : Image w)
    (σ : List Op) (s k entry fail i : ℕ) (o : Op) (bad : Prop) (S B : ℝ) (z : Config w) : Prop :=
  ∃ t, (∀ j < t, ¬IsCompleted R (run R η z j)) ∧
    (∀ j ≤ t, LeReal (usedCells (run R η z j)) S) ∧
    let y := run R η z t
    ((∃ out, IsCompleted R y ∧ Invariant img σ k entry (i+1) y ∧
       y.output = z.output ++ out ∧ OperationResult k (textAt σ i) o out ∧ (¬bad → (t : ℝ) ≤ B)) ∨
     (∃ κ P, o = .qry κ P ∧ bad ∧ y.output = z.output ∧ y.pc = fail ∧ Pending img s k i σ P κ y))

/-- The extension is responsible for a fast path and for signaling failure.
No fallback ledger or raw-text maintenance is required. -/
def Core (c : ℝ) (e : ℕ) (a : ℝ) (l p : ℕ) (ed qu : ℕ → Program) (A : ℝ) (d : ℕ) : Prop :=
  let entry := startPc l p
  let edit := wrap false entry ed
  let query := wrap true entry (extend entry qu)
  let R := machineOf l p edit query
  let upd := endPc entry
  let hard := hardPc l p edit
  0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ → 4^k < s →
    ∀ w : ℕ, d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
    let L := Real.logb 2 s
    let F := c^k * L^k / (Nat.factorial k : ℝ)
    let space := A * s * F * L^e
    ∃ (fault : ℕ → Set (ℕ → BitVec w)) (img : (ℕ → BitVec w) → Image w),
      (∀ i < σ.length, coinMeasure w (fault i) ≤ ENNReal.ofReal ((s : ℝ)^(-a))) ∧
      (∀ η, Stable (img η)) ∧
      (∀ η z, Initialized l p k s (observe (initConfig w [k,s])) (observe z) →
        z.coinPos = 0 → img η [] [] 0 z.mem) ∧
      (∀ η es ts coins m, img η es ts coins m → (m flagCell).toNat = 0 ∧ (m 129).toNat = s) ∧
      ∀ η i o v, σ[i]? = some o → Invariant (img η) σ k entry i v →
        LeReal (usedCells v) space ∧
        ∀ u, Result entry upd hard o k i (textAt σ i) [] (feed v o.words) u →
          u.coinPos = v.coinPos →
          (∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none) →
          let pc := nextPc (isQuery o) entry (slotPc l p edit o)
          ∀ z, AfterGate u z pc →
            Attempt R η (img η) σ s k entry (pc+(qu pc).length) i o (η ∈ fault i) space
              (A * (F + queryCharge k σ i) * L^e) z

def Spec : Prop :=
  ∃ c : ℝ, 192 ≤ c ∧ ∃ e : ℕ, ∀ a : ℝ, 0 < a →
    ∃ (l p : ℕ) (ed qu : ℕ → Program) (A : ℝ) (d : ℕ), Core c e a l p ed qu A d

end DynApproxIdx.Main.ReplayArray


