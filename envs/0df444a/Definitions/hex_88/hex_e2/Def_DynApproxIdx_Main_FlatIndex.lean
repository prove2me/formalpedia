-- Prove2me | Definitions.hex_88.hex_e2.Def_DynApproxIdx_Main_FlatIndex
-- name    : DynApproxIdx_Main_FlatIndex
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-15T22:56:42.114851+00:00
-- url     : https://prove2.me/theorems/88e2806c-a057-5c6e-984a-b775f921aa8b
-- title:
--   Array handlers and the scale test for fixed-scale approximate indexing
-- statement:
--   The program stores the text in order starting at address $160$. On insertion it moves the suffix one cell to the right in descending order. On deletion it moves the suffix one cell to the left in ascending order. A query reads the pattern immediately after the text and runs the existing bounded search. Both handlers update the operation counter before returning to dispatch.
--
--   A five-instruction test distinguishes $s\le 4^k$ from $s>4^k$, where $s$ is the fixed scale and $k$ is the allowed distance. In the first range the cubic factor of exhaustive search is affordable since $s^3 3^k\le 192^k$. In the second range the test jumps to a supplied extension. The predicate $\mathrm{SmallSpec}$ specifies this extension only for $4^k<s$. It uses the original fixed-scale memory and time bounds and keeps the scale in header cell $129$ across operations.
-- source:
--   Auxiliary construction for DynApproxIdx.Main.local_window_handlers (https://prove2.me/theorems/78fbe73a-f450-56a1-9bf8-d417420329a4) in the Dynamic Approximate Text Indexing mission. Uses the mission's NativeRawPatternInput and NativeRawSearch specifications, and the restricted sequence model of Definition 3.3, §3.2 of P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing. The array implementation and the split at s = 4^k are auxiliary choices for this formalization.

import Definitions.hex_90.hex_87.Def_DynApproxIdx_Main_LocalWindowHandlers
import Definitions.hex_d2.hex_25.Def_DynApproxIdx_Main_NativeRawPatternInput
import Definitions.hex_bd.hex_c1.Def_DynApproxIdx_Main_NativeRawSearch

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.FlatIndex

/-- The suffix moves backwards on insertion and forwards on deletion.
Register 45 holds the zero-based position and register 5 the active length. -/
def right : Cmd := .whileLt (reg 45) (reg 5)
  (.seq (.store (160 + reg 5) (.load (159 + reg 5))) (.set 5 (reg 5 - 1)))
def left : Cmd := .whileLt (reg 45 + 1) (reg 5)
  (.seq (.store (160 + reg 45) (.load (161 + reg 45))) (.set 45 (reg 45 + 1)))

def insertCmd : Cmd := .seq right (.seq (.store (160 + reg 45) (reg 46))
  (.store 131 (.load 131 + 1)))
def eraseCmd : Cmd := .seq left (.store 131 (.load 131 - 1))
def editCmd : Cmd := .ifLt (reg 4) 1 insertCmd eraseCmd

/-- The query reads the pattern just beyond the text, then uses a fixed
workspace after the pattern to enumerate alignments. -/
def stage : Cmd := .set 16 (160 + reg 5)
def setup : Cmd :=
  .seq (.set 17 160) <| .seq (.set 31 (reg 4 / 4)) <|
  .seq (.set 37 (reg 16 + reg 0)) <| .seq (.set 1 (reg 0)) <|
  .seq (.set 2 (reg 5)) <| .seq (.set 0 (reg 6)) (.set 4 (reg 4 % 2))
def queryCmd : Cmd :=
  .seq stage (.seq NativeRawPatternInput.program (.seq setup NativeRawSearch.program))
def finish : Cmd := .store 130 (.load 130 + 1)
def body (q : Bool) : Cmd := .seq (if q then queryCmd else editCmd) finish

/-- Correctness of the editing fragment, including the frame outside the
text and the length field. -/
def EditSpec : Prop :=
  editCmd.room ∧ ∀ (R p : ℕ) (T : List ℕ) (u : NatState) (o : Op),
    200 + T.length < R → wordsAt u.mem 160 T → (∀ x ∈ T, x < R) →
    u.mem 131 = T.length → u.mem 5 = T.length → u.mem 45 = p →
    ((∃ x, o = .ins p x ∧ u.mem 4 = 0 ∧ u.mem 46 = x ∧ x < R ∧ p ≤ T.length) ∨
      (o = .del p ∧ u.mem 4 = 1 ∧ p < T.length)) →
    ∃ n v, n ≤ 3 * T.length + 4 ∧ BEval R editCmd u n v ∧
      v.input = u.input ∧ v.output = u.output ∧ v.mem 131 = (o.apply T).length ∧
      wordsAt v.mem 160 (o.apply T) ∧
      ∀ j, 128 ≤ j → j ≠ 131 → (j < 160 ∨ 160 + T.length < j) → v.mem j = u.mem j

/-- Correctness of the query fragment, including the frame needed to keep the text. -/
def QuerySpec : Prop :=
  queryCmd.room ∧ ∀ (R k : ℕ) (P T : List ℕ) (κ : QKind) (u : NatState),
    200 + T.length + P.length < R → k < R →
    NativeApproximatePath.paths (ShortWindow.canEdit κ) k < R →
    (∀ x ∈ P, x < R) → (∀ x ∈ T, x < R) → wordsAt u.mem 160 T →
    u.mem 0 = P.length → u.mem 4 = 2 + κ.code → u.mem 5 = T.length →
    u.mem 6 = k → u.input = P →
    ∃ n v out, n ≤ NativeRawSearch.work P.length T.length k κ + 4 * P.length + 10 ∧
      BEval R queryCmd u n v ∧ v.input = [] ∧ v.output = u.output ++ out ∧
      AnswerOK k P T out κ ∧ ∀ j, 128 ≤ j →
      (j < 160 + T.length ∨ 200 + T.length + P.length ≤ j) → v.mem j = u.mem j

def guardCode (skip : ℕ) : Program :=
  [.one 7, .add 8 6 6, .shl 7 7 8, .sub 7 7 129, .bltz 7 skip]

def blockCode (q : Bool) (entry pc : ℕ) : Program :=
  (body q).emit.code pc ++ [.jmp entry]

def nextPc (q : Bool) (entry pc : ℕ) :=
  pc + 5 + (blockCode q entry (pc+5)).length

def wrap (q : Bool) (entry : ℕ) (small : ℕ → Program) (pc : ℕ) : Program :=
  let skip := nextPc q entry pc
  guardCode skip ++ blockCode q entry (pc+5) ++ small skip

def isQuery : Op → Bool
  | .qry _ _ => true
  | _ => false

open DynApproxIdx.Main.FixedScaleController (Initialized observe)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc overhead Result)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeGoodPathSupport (combined)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (AfterGate slotPc Reentry Step)

/-- The extension is entered after the five instructions that test the scale.
It may use the entire installed program, including the fallback. -/
def Small (c : ℝ) (e : ℕ) (a : ℝ) (levels power : ℕ)
    (ed qu : ℕ → Program) (A : ℝ) (d : ℕ) : Prop :=
  let entry := startPc levels power
  let edit := wrap false entry ed
  let query := wrap true entry qu
  let R := machineOf levels power edit query
  let upd := endPc entry
  let hard := hardPc levels power edit
  0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ → 4^k < s →
    ∀ w : ℕ, d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
    let L := Real.logb 2 s
    let F := c^k * L^k / (Nat.factorial k : ℝ)
    let space := A * s * F * L^e
    let sc := s + maxLen k σ + maxWord σ
    let M := maxLen k σ + k + 1
    let N := σ.length
    ∃ (X E C : ℕ) (fault : ℕ → Set (ℕ → BitVec w)) (img : (ℕ → BitVec w) → Image w),
      ((X + N*E + C : ℕ) : ℝ) ≤ space ∧ overhead ≤ C ∧
      (∀ i < N, coinMeasure w (fault i) ≤ ENNReal.ofReal ((s : ℝ)^(-a))) ∧
      (∀ η, Stable (img η)) ∧
      (∀ η z, Initialized levels power k s (observe (initConfig w [k,s])) (observe z) →
        z.coinPos = 0 → img η [] [] 0 z.mem) ∧
      (∀ η es ts coins m, img η es ts coins m → (m flagCell).toNat = 0 ∧ (m 129).toNat = s) ∧
      ∀ η i o v, σ[i]? = some o → Invariant (img η) σ k entry i v →
        LeReal (usedCells v) space ∧
        ∀ u, Result entry upd hard o k i (textAt σ i) [] (feed v o.words) u →
          u.coinPos = v.coinPos →
          (∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none) →
          ∀ z, AfterGate u z (nextPc (isQuery o) entry (slotPc levels power edit o)) →
            Step R η (Invariant (combined (img η) (η ∈ fault i) sc M X E N C) σ k entry)
              (η ∈ fault i) (η ∉ fault i)
              (Reentry levels power edit sc M X E N C k i σ o) i k (textAt σ i) o space
              (A * (F + queryCharge k σ i) * L^e) z

/-- Uniformity in the range of small thresholds. -/
def SmallSpec : Prop :=
  ∃ c : ℝ, 192 ≤ c ∧ ∃ e : ℕ, ∀ a : ℝ, 0 < a →
    ∃ (levels power : ℕ) (edit query : ℕ → Program) (A : ℝ) (d : ℕ),
      Small c e a levels power edit query A d


end DynApproxIdx.Main.FlatIndex


