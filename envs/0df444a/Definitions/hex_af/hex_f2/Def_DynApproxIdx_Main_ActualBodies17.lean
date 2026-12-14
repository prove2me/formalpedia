-- Prove2me | Definitions.hex_af.hex_f2.Def_DynApproxIdx_Main_ActualBodies17
-- name    : DynApproxIdx_Main_ActualBodies17
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T10:05:30.595799+00:00
-- url     : https://prove2.me/theorems/aff26d53-ba21-54f7-b3ad-336b445fab59
-- title:
--   The actual-body edit certificate and the assembled update program
-- statement:
--   **Definition.** The three-run certificate an edit branch has to supply before the fixed-scale `EditSupport` conclusion follows: a conditional first-seed prefix, a raw letter edit, and a final-image directory pass, each with its real native `BEval` execution and its space/time facts, plus the one numerical statement that closes the accounting — the directory cost and its slack inside the envelope $\mathrm{dirEnv}(s) = 35\cdot \mathrm{relay}(H)$.
--
--   The definition also fixes the assembled program (`committedUpdateBody`: conditional seed, bracketed raw edit, directory iterator, one shared operation-counter commit), the update position map, `committedUpdates`, `finalUniformImage17` and the word-width function `handlerWidth`. It asserts no execution and no resource bound — the proof module consumes the certificate separately, which is why the interface can be published before the instance exists.
--
--   **Why this shape.** The edit branch is the only place where three different native runs have to be composed end to end, and each has its own accounting: the seed is bounded by the initial cell count, the raw edit by the history room budget, and the directory pass by the emitted footprint. Packaging them as one certificate with the numerical envelope as its last field keeps the one unproved runtime inequality ($\text{directory} + \text{slack} \le \mathrm{dirEnv}(s)$) visible instead of burying it inside a composed hypothesis.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the edit-branch resource certificate of the fixed-scale image, extending DynApproxIdx_Main_ReachableSplitLedgerImage (d4d34fa8-d91b-5e36-9482-fc25228a8e75) and DynApproxIdx_Main_GrowthBudget17 (5ac56010-d716-551d-b023-ee0ca6f52858).

import Definitions.hex_d4.hex_d3.Def_DynApproxIdx_Main_ReachableSplitLedgerImage
import Definitions.hex_51.hex_c6.Def_DynApproxIdx_Main_FixedScaleImageInterface
import Definitions.hex_5a.hex_c5.Def_DynApproxIdx_Main_GrowthBudget17
import Definitions.hex_20.hex_fd.Def_DynApproxIdx_Main_NativeCommitFixedScaleOperation
import Definitions.hex_00.hex_9b.Def_DynApproxIdx_Main_NativeFallbackFits
import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode
import Definitions.hex_9a.hex_94.Def_DynApproxIdx_Main_NativeEditDirectoryWalk
import Definitions.hex_6b.hex_15.Def_DynApproxIdx_Main_NativeRawBaseEditMeaning
import Definitions.hex_3d.hex_24.Def_DynApproxIdx_Main_NativeLetterIngress
import Definitions.hex_d2.hex_86.Def_DynApproxIdx_Main_NativeAssembleFixedScale
import Definitions.hex_a2.hex_21.Def_DynApproxIdx_Main_NativeAssembleCoinFixedScale
import Definitions.hex_15.hex_d1.Def_DynApproxIdx_Main_NativeRestrictedTrace
import Definitions.hex_02.hex_50.Def_DynApproxIdx_Main_NativeRawSearchSpace
import Definitions.hex_e3.hex_c2.Def_DynApproxIdx_Main_MeasuredCompanionSweep
import Definitions.hex_75.hex_19.Def_DynApproxIdx_Main_NativePersistentSplice


set_option autoImplicit false

/-!
Definitions for the E17 actual-body edit reduction.  No execution or resource
bound is asserted here.  The certificate packages three real native runs and
the numerical directory envelope; the proof module consumes it separately.
-/

namespace DynApproxIdx.Main.FixedScaleInterface
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (machine startPc endPc charge overhead)
def updatePosition : Op → ℕ
  | .ins p _ => p
  | .del p => p
  | .qry _ _ => 0

def committedUpdates (entry : ℕ) (body : ℕ → Program) : ℕ → Program := fun upd =>
  body upd ++ NativeCommitFixedScaleOperation.code (upd + (body upd).length) entry
end DynApproxIdx.Main.FixedScaleInterface

namespace DynApproxIdx.Main.NativeSimpleEdit
open DynBrooks RangeTree.RAM
open FixedScaleController (header observe)
open FixedScaleDispatch (Header)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
structure EditBody {w : ℕ} (R : Program) (η : ℕ → BitVec w)
    (image : Image w) (σ : List Op) (k commit i : ℕ) (u : Config w) (limit : ℕ) : Type where
  cost : ℕ
  pc : (run R η u cost).pc=commit
  input : (run R η u cost).input=[]
  output : (run R η u cost).output=u.output
  header : Header (run R η u cost) k (textAt σ (i+1)).length i
  nextImage : image (editHistory σ (i+1)) (textAt σ (i+1))
    (run R η u cost).coinPos (run R η u cost).mem
  cost_le : cost ≤ limit
  no_earlier : ∀ j < cost, ¬ IsCompleted R (run R η u j)
  stepwise_space : ∀ j ≤ cost, usedCells (run R η u j) ≤ usedCells u+j

structure EditPrefix {w : ℕ} (R : Program) (η : ℕ → BitVec w) (u : Config w)
    (rawStart k oldLength opIdx limit : ℕ) : Type where
  cost : ℕ
  cost_le : cost ≤ limit
  pc : (run R η u cost).pc = rawStart
  input : (run R η u cost).input = []
  output : (run R η u cost).output = u.output
  header : Header (run R η u cost) k oldLength opIdx
  no_earlier : ∀ j < cost, ¬ IsCompleted R (run R η u j)
  stepwise_space : ∀ j ≤ cost, usedCells (run R η u j) ≤ usedCells u + j

structure EditBodySlack {w : ℕ} (R : Program) (η : ℕ → BitVec w)
    (image : Image w) (σ : List Op) (k commit i : ℕ) (u : Config w)
    (limit slack : ℕ) : Type where
  cost : ℕ
  pc : (run R η u cost).pc = commit
  input : (run R η u cost).input = []
  output : (run R η u cost).output = u.output
  header : Header (run R η u cost) k (textAt σ (i+1)).length i
  nextImage : image (editHistory σ (i+1)) (textAt σ (i+1))
    (run R η u cost).coinPos (run R η u cost).mem
  cost_le : cost ≤ limit
  no_earlier : ∀ j < cost, ¬ IsCompleted R (run R η u j)
  stepwise_space : ∀ j ≤ cost, usedCells (run R η u j) ≤
    usedCells u + (limit : ℕ∞) + (slack : ℕ∞)
end DynApproxIdx.Main.NativeSimpleEdit

namespace DynApproxIdx.Main.Wave7Independent
open DynBrooks RangeTree.RAM
open NativeRejectedHardQuery (flagCell)
def clearFlagCmd : Cmd := .store (.lit flagCell) (.lit 0)
end DynApproxIdx.Main.Wave7Independent

namespace DynApproxIdx.Main.Wave12Edit
open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header directory observe)
open NativeRejectedHardQuery (flagCell)
open NativeLetterIngress (Edit allocated duration)
open NativeRawBaseEditMeaning (replacement edited)
open RangeTree.RAM.Expr (reg)
def setFlagCmd : Cmd := .store (.lit flagCell) (.lit 1)
def bracketedEdit : Cmd :=
  setFlagCmd.seq (NativeRunRejectedEdit.program.seq Wave7Independent.clearFlagCmd)
def bracketedEditLimit (t old : Table) (e : Edit) (i id : ℕ) : ℕ :=
  (bracketedEdit.emit.size + 2) *
    (duration t (old.map encode) e + 37 +
      spliceTicks old (replacement e id) i e.oldLength)

def dynamicInverseExpr : Expr := 69 * Expr.load (.lit (header + 7)) + 22
def dynamicSeedPre : Cmd :=
  Cmd.seq (.store (.lit 149) (reg 45))
    (Cmd.seq (.store (.lit 150) (reg 46))
      (Cmd.seq (.store (.lit 151) (reg 4))
        (Cmd.seq (.set 48 dynamicInverseExpr) setFlagCmd)))
def dynamicEmptySeed : Cmd :=
  Cmd.seq dynamicSeedPre (Cmd.seq NativeEnterRejectedMode.program
    (Cmd.seq (.set 45 (.load (.lit 149)))
      (Cmd.seq (.set 46 (.load (.lit 150)))
        (Cmd.seq (.set 4 (.load (.lit 151)))
          (Cmd.seq (.store (.lit 137) (.lit 0))
            (Cmd.seq Wave7Independent.clearFlagCmd
              (Cmd.seq (.store (.lit 149) (.lit 0))
                (.store (.lit 150) (.lit 0)))))))))
def dynamicEmptySeedFull : Cmd := Cmd.seq dynamicEmptySeed (.store (.lit 151) (.lit 0))
def firstRadix (a : ℕ) : ℕ := if 2 < a then a + 1 else 3
def firstRadixCmd : Cmd :=
  .ifLt 2 (reg 46) (.store (.lit 138) (reg 46 + 1)) (.store (.lit 138) 3)
def dynamicFirstSeed : Cmd := Cmd.seq dynamicEmptySeedFull firstRadixCmd
end DynApproxIdx.Main.Wave12Edit

namespace DynApproxIdx.Main.Wave16Edit
open DynBrooks RangeTree.RAM
open FixedScaleController (directory)
open FixedScaleInterface
open Wave12Edit
def conditionalFirstSeed : Cmd :=
  NativeParseInfo.whenEq 0 (.load (.lit directory)) dynamicFirstSeed

def rawPC (upd : ℕ) : ℕ := upd + conditionalFirstSeed.emit.size
def directoryPC (upd : ℕ) : ℕ := rawPC upd + bracketedEdit.emit.size
def combinedUpdateBody (upd : ℕ) : Program :=
  (conditionalFirstSeed.emit.code upd ++ bracketedEdit.emit.code (rawPC upd)) ++
    NativeEditDirectoryWalk.code (directoryPC upd)

def handlerWidth (d₀ : ℕ) : ℕ := max (recommendedD d₀) NativeFallbackFits.fallbackWidth
end DynApproxIdx.Main.Wave16Edit

namespace DynApproxIdx.Main.Wave9RouteA
open DynBrooks
open NativeLetterIngress
def editOfOp : Op → NativeLetterIngress.Edit
  | .ins _ a => .insertion a
  | .del _ => .deletion
  | .qry _ _ => .insertion 0
end DynApproxIdx.Main.Wave9RouteA

namespace DynApproxIdx.Main.Wave17Counting
open DynBrooks RangeTree.RAM
open FixedScaleController (arenaSize levels firstSource)
open FixedScaleInterface
open NativeNumericFormation
open Wave12Counting (scaleBound windowBound initialCells)
open Wave12Edit (historyRoomBudget)
def finalUniformImage17 (w k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) :
    (ℕ → BitVec w) → NativeDirectFixedScaleInvariant.Image w :=
  Wave14Counting.reachableUniformImage w (scaleBound k s σ) (windowBound k σ)
    (growthBudget17 0 1 k s σ)
    (historyRoomBudget (windowBound k σ) σ.length) σ.length 0 1 s ops
end DynApproxIdx.Main.Wave17Counting

namespace DynApproxIdx.Main.Wave17Edit
open FixedScaleController (arenaSize levels)
open Wave16Edit
def conditionalPrefixLimit : ℕ := (conditionalFirstSeed.emit.size + 2) * 34

def nativeDirectoryEnvelope17 (s : ℕ) : ℕ :=
  35 * CountingAudit.hierarchyRelayAllowance (levels 0 s)
end DynApproxIdx.Main.Wave17Edit

namespace DynApproxIdx.Main.Wave18Edit

open DynBrooks
open RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header arenaSize levels)
open FixedScaleDispatch (machine startPc endPc charge overhead)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeAssembleCoinFixedScale (Handoff)
open NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open FixedScaleInterface
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open Wave9RouteA (editOfOp)
open Wave12Counting
open Wave12Edit
open Wave14Counting
open Wave16Edit
open Wave17Edit
open Wave17Counting

/- m3's arithmetic envelope is reused.  No template-fuel proof of the
remaining runtime inequality is asserted. -/

/-- Actual raw and directory executions for the concrete installed update
program, together with the single D09 resource envelope. -/
def ActualBodiesAt17 (queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry combinedUpdateBody
  let hard := upd + (updates upd).length
  let commit := upd + (combinedUpdateBody upd).length
  let R := machine 0 1 updates queries
  let L := Real.logb 2 s
  let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := countingK17 C₀ * s * F * L ^ 3
  ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
    σ[i]? = some o →
    Invariant (finalUniformImage17 w k s σ ops η) σ k entry i v →
    (∀ κ pat, o ≠ .qry κ pat) → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ (n inv B top : ℕ) (t old : Table) (names : List ParseSymbol)
        (pre directory slack id : ℕ) (rawImage : Image w),
        NativeRejectedLive.Live (cap (scaleBound k s σ)) (arenaSize 0 1 s)
          inv B top t names old (textAt σ i)
          (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)) ∧
        cellsIn (Function.update v.mem flagCell 1)
          (counted (arenaSize 0 1 s) inv (windowBound k σ)) ≤
            ((n * growthBudget17 0 1 k s σ : ℕ) : ℕ∞) ∧
        n < σ.length ∧ pre ≤ conditionalPrefixLimit ∧
        directory + slack ≤ nativeDirectoryEnvelope17 s ∧
        ∃ preBody : EditPrefix R η u (rawPC upd) k (textAt σ i).length i pre,
          ∃ rawBody : EditBody R η rawImage σ k (directoryPC upd) i
            (run R η u preBody.cost)
            (bracketedEditLimit t old (editOfOp o)
              (FixedScaleInterface.updatePosition o) id),
            ∃ _directoryBody : EditBodySlack R η
              (finalUniformImage17 w k s σ ops η) σ k commit i
              (run R η (run R η u preBody.cost) rawBody.cost) directory slack,
              True
end DynApproxIdx.Main.Wave18Edit


