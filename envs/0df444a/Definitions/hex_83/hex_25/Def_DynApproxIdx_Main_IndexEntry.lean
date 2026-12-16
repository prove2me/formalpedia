-- Prove2me | Definitions.hex_83.hex_25.Def_DynApproxIdx_Main_IndexEntry
-- name    : DynApproxIdx_Main_IndexEntry
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-15T23:22:49.841831+00:00
-- url     : https://prove2.me/theorems/83253f47-e524-5ec0-8f69-759d68603a55
-- title:
--   Buffered queries, constant-time edit logging, and the private index memory
-- statement:
--   The entry program for an update writes a three-word log record, advances the log cursor and maintains the current text length and operation count. The entry program for a query reads the pattern into a protected interval and prepares both the metric and reporting flags.
--
--   At scale $s$, the index stores its persistent data at addresses $200+1024s+j$ for $j\ge0$. This part of memory is initially zero. The data structure receives a decoded edit or a buffered query, with no remaining input. It returns with the lower heap unchanged. An exceptional query may signal rejection by falling through without output and with the pattern parameters restored. The controller handles the recovery code separately. The service bound counts every nonzero cell in the private region at every intermediate step. The low region has $O(s)$ cells and is charged by the composition theorem.
-- source:
--   Auxiliary RAM construction for DynApproxIdx.Main.logged_index_attempts (https://prove2.me/theorems/d6ca1839-c4b3-5fd5-85c7-9fab69546c5f) with the restricted sequence model of Definition 3.3 in P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing. The memory partition, entry programs and postconditions are specific to this proof.

import Definitions.hex_ca.hex_42.Def_DynApproxIdx_Main_ReplayArray

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.IndexEntry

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
open DynApproxIdx.Main.ReplayArray
def nextRecord : Expr := 200 + 8 * .load 129 + 3 * .load 141

def appendEdit : Cmd :=
  .seq (.store nextRecord (reg 4)) <|
  .seq (.store (nextRecord + 1) (reg 45)) <|
  .seq (.ifLt (reg 4) 1
    (.seq (.store (nextRecord + 2) (reg 46)) (.store 131 (reg 5 + 1)))
    (.seq (.store (nextRecord + 2) 0) (.store 131 (reg 5 - 1)))) <|
  .seq (.store 141 (.load 141 + 1)) (.store 130 (.load 130 + 1))

def bufferQuery : Cmd :=
  .seq (.set 16 (161 + 4 * .load 129)) <| .seq NativeRawPatternInput.program <|
  .seq (.set 17 160) <| .seq (.set 31 (reg 4 / 4)) <|
  .seq (.set 37 (reg 16 + reg 0)) <| .seq (.set 51 (reg 4 % 2)) <|
  .seq (.set 1 (reg 0)) <| .seq (.set 2 (reg 5)) <|
  .seq (.set 0 (reg 6)) (.store 130 (.load 130 + 1))

def prep (q : Bool) := if q then bufferQuery else appendEdit
def inject (a : Cmd) (fast : ℕ → Program) (pc : ℕ) : Program :=
  a.emit.code pc ++ fast (pc+a.emit.size)

def high (s j : ℕ) := 200+1024*s+j
def slice {w : ℕ} (s : ℕ) (m : ℕ → BitVec w) : ℕ → BitVec w := fun j => m (high s j)
noncomputable def resident {w : ℕ} (s : ℕ) (m : ℕ → BitVec w) : ℕ∞ := {j | slice s m j ≠ 0}.encard

def PreparedPattern (s k n : ℕ) (κ : QKind) (P : List ℕ) (m : ℕ → ℕ) : Prop :=
  wordsAt m (161+4*s) P ∧ m 0 = k ∧ m 1 = P.length ∧ m 2 = n ∧
  m 16 = 161+4*s ∧ m 17 = 160 ∧ m 31 = (if ShortWindow.canEdit κ then 1 else 0) ∧
  m 37 = 161+4*s+P.length ∧ m 51 = (if reportingKind κ then 1 else 0)

def Args {w : ℕ} (s k n : ℕ) (o : Op) (x : Config w) : Prop :=
  let m := (observe x).mem
  x.input = [] ∧ m 129 = s ∧ m 4 = FixedScaleDispatch.tag o ∧ m 5 = n ∧ m 6 = k ∧
  match o with
  | .ins p a => m 45 = p ∧ m 46 = a
  | .del p => m 45 = p
  | .qry κ P => PreparedPattern s k n κ P m

/-- Only the private address range is charged to the data structure.
The lower part of memory must be returned intact. -/
def Service {w : ℕ} (f : ℕ → Program) (η : ℕ → BitVec w) (I : Image w)
    (σ : List Op) (s k i : ℕ) (o : Op) (bad : Prop) (S B : ℝ) : Prop :=
  ∀ (R : Program) (pc : ℕ) (x : Config w), x.pc = pc → At R pc (f pc) →
    Args s k (textAt σ i).length o x →
    I (editHistory σ i) (textAt σ i) x.coinPos (slice s x.mem) →
    ∃ t, (∀ j < t, ¬IsCompleted R (run R η x j)) ∧
      (∀ j ≤ t, LeReal (resident s (run R η x j).mem) S) ∧
      let y := run R η x t
      y.input = [] ∧ (∀ j, 128 ≤ j → j < high s 0 → y.mem j = x.mem j) ∧
      I (editHistory σ (i+1)) (textAt σ (i+1)) y.coinPos (slice s y.mem) ∧
      ((∃ out, y.pc = startPc 0 0 ∧ y.output = x.output ++ out ∧
         OperationResult k (textAt σ i) o out ∧ (¬bad → (t : ℝ) ≤ B)) ∨
       (∃ κ P, o = .qry κ P ∧ bad ∧ y.output = x.output ∧ y.pc = pc+(f pc).length ∧
          PreparedPattern s k (textAt σ i).length κ P (observe y).mem))

/-- The index starts in zeroed private memory and receives the old length
and a decoded update or a buffered pattern. -/
def Index (c : ℝ) (e : ℕ) (a : ℝ) (ed qu : ℕ → Program) (A : ℝ) (d : ℕ) : Prop :=
  0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ → 4^k < s →
    ∀ w : ℕ, d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
    let L := Real.logb 2 s
    let F := c^k * L^k / (Nat.factorial k : ℝ)
    let space := A * s * F * L^e
    ∃ (fault : ℕ → Set (ℕ → BitVec w)) (I : (ℕ → BitVec w) → Image w),
      (∀ i < σ.length, coinMeasure w (fault i) ≤ ENNReal.ofReal ((s : ℝ)^(-a))) ∧
      (∀ η, I η [] [] 0 (fun _ => 0)) ∧
      ∀ η i o, σ[i]? = some o →
        (∀ coins m, I η (editHistory σ i) (textAt σ i) coins m →
          LeReal {j | m j ≠ 0}.encard space) ∧
        ((∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none) →
          Service (if isQuery o then qu else ed) η (I η) σ s k i o (η ∈ fault i) space
            (A * (F + queryCharge k σ i) * L^e))

def Spec : Prop :=
  ∃ c : ℝ, 192 ≤ c ∧ ∃ e : ℕ, ∀ a : ℝ, 0 < a →
    ∃ (ed qu : ℕ → Program) (A : ℝ) (d : ℕ), Index c e a ed qu A d

end DynApproxIdx.Main.IndexEntry


