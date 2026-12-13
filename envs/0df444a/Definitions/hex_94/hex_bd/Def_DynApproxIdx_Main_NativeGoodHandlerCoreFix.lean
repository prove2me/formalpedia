-- Prove2me | Definitions.hex_94.hex_bd.Def_DynApproxIdx_Main_NativeGoodHandlerCoreFix
-- name    : DynApproxIdx_Main_NativeGoodHandlerCoreFix
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T14:08:11.296811+00:00
-- url     : https://prove2.me/theorems/94bdffe0-c0cb-569a-bb8e-66a64d516cf8
-- title:
--   Good-path handler contract (corrected): fallback windows measured in characters
-- statement:
--   The good-path handler contract for the fixed-scale machine, with the fallback storage measured in
--   characters rather than in the largest delivered word.
--
--   The contract asks for two program families — an accepted update handler and an accepted
--   residual-query handler — together with a lifetime coin-tape event of probability at least
--   $1-s^{-b}$, a stable good-mode image established by initialization, a fallback flag that is clear in
--   good mode, and, for every operation of every restricted sequence, a post-gate run that either
--   completes the operation with the next invariant and the correct answer inside its time budget, or,
--   off the good event, reaches the re-entry configuration holding the exact fallback image of the text
--   before that operation.
--
--   The difference from `DynApproxIdx_Main_NativeGoodHandlerCore` is the size of the fallback windows.
--   That node used $M=\text{maxLen}+\text{maxWord}+1$ and $sc=s+\text{maxLen}+\text{maxWord}$, where
--   `maxWord` is the largest *value* delivered to the machine. Since a restricted sequence may insert an
--   arbitrarily large letter, `maxWord` is unbounded while the allowance
--   $K s (c^k L^k / k!) L^e$ does not depend on it, so the allocation conjunct
--   $129+X+N E+2M+8+C\le \text{space}$ was unsatisfiable — indeed the original node is false.
--
--   Here the windows are bounded by `patBound k σ = maxLen k σ + k`: the text snapshot needs `maxLen`
--   cells, and a pattern that is not answered directly satisfies $|P|\le|T|+k\le \text{maxLen}+k$.
--   Longer patterns are streamed by the dispatcher and never stored, so they do not enter the bound, and
--   the alphabet no longer appears in a cell count.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission, §3.2 and §9. Correction of the allocation defect in DynApproxIdx_Main_NativeGoodHandlerCore, where a cell count was bounded by the largest letter value.

import Definitions.hex_91.hex_44.Def_DynApproxIdx_Main_NativeGoodPathCore
import Definitions.hex_68.hex_ef.Def_DynApproxIdx_Main_NativeFallbackReentry

namespace DynApproxIdx.Main.NativeGoodHandlerCoreFix
open DynBrooks
open FixedScaleController (Initialized observe)
open FixedScaleDispatch (startPc endPc overhead widthD charge Result Header)
open NativeAssembleCoinFixedScale (Handoff)
open NativeRestrictedTrace (OperationResult)
open NativeFallbackLedger (FallbackAt)
open NativeRejectedHardQuery (flagCell gateTime)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeFallbackQueryOperation (machineOf hardPc)
open NativeGoodPathSupport (combined)
open NativeFallbackFits (fallbackWidth)

/-- The number of cells a fallback window has to hold: the text snapshot (`maxLen`) and the
pattern of a *residual* query, which satisfies `|P| ≤ |T| + k`.  Directly answered patterns may be
longer, but they are streamed and never stored, so they do not enter this bound.

This replaces `maxLen + maxWord + 1` from `NativeGoodHandlerCore`.  `maxWord` is the largest *value*
delivered to the machine, so it grows with the alphabet, while the allowance
`space = K*s*(c^k L^k / k!)*L^e` does not; that mismatch made the original spec unsatisfiable for
sequences carrying a large letter. -/
def patBound (k : ℕ) (σ : List Op) : ℕ := maxLen k σ + k


/-- The pc at which a good-path handler starts, after the gate of the operation's slot. -/
def slotPc (levels power : ℕ) (goodEdit : ℕ→Program) : Op → ℕ
  | .qry .. => NativeFallbackGate.accepted flagCell (hardPc levels power goodEdit)
  | _ => NativeInstallUpdateHandlers.goodEntry (endPc (startPc levels power))

/-- A configuration reached by the gate from the handoff `u`. -/
structure AfterGate {w : ℕ} (u c : Config w) (pc : ℕ) : Prop where
  pc : c.pc=pc
  input : c.input=u.input
  output : c.output=u.output
  coins : c.coinPos=u.coinPos
  mem : ∀ j,RangeTree.RAM.Outside 64 j → j≠7 → j≠8 → c.mem j=u.mem j

/-- The re-entry configuration of `NativeFallbackReentry` for operation `i`. -/
def Reentry {w : ℕ} (levels power : ℕ) (goodEdit : ℕ→Program) (sc M X E N C k i : ℕ) (σ : List Op) (o : Op)
    (d : Config w) : Prop :=
  Result (startPc levels power) (endPc (startPc levels power)) (hardPc levels power goodEdit) o k i (textAt σ i) []
    (feed d o.words) d ∧ Header d k (textAt σ i).length i ∧
  FallbackAt sc M X E N C (editHistory σ i).length (textAt σ i) d.mem

/-- One run of a good-path handler from `c`: it either completes the operation with the next
invariant, or, off the good event, reaches a re-entry configuration without output. -/
def Step {w : ℕ} (R : Program) (η : ℕ→BitVec w) (I : ℕ → Config w → Prop) (bad good : Prop)
    (reentry : Config w → Prop) (i k : ℕ) (T : List ℕ) (o : Op) (space budget : ℝ) (c : Config w) : Prop :=
  ∃ cost : ℕ,(∀ j<cost,¬IsCompleted R (run R η c j)) ∧ (∀ j≤cost,LeReal (usedCells (run R η c j)) space) ∧
    ((∃ out,IsCompleted R (run R η c cost) ∧ I (i+1) (run R η c cost) ∧ (run R η c cost).output=c.output++out ∧
      OperationResult k T o out ∧ (good → (cost : ℝ)≤budget)) ∨
     (bad ∧ (run R η c cost).output=c.output ∧ reentry (run R η c cost)))

/-- `CoreRealizes` with the operation contract replaced by the good-path handler contract after
the gate: the good-mode image has the flag cleared, the dispatcher and the gate have room, and
from every configuration after the gate the handler takes a `Step`. -/
def HandlerRealizes (c : ℝ) (e : ℕ) (b : ℝ) (levels power d₀ C₀ : ℕ)
    (goodEdit goodQuery : ℕ→Program) (K : ℝ) (d : ℕ) : Prop :=
  let R:=machineOf levels power goodEdit goodQuery
  let entry:=startPc levels power
  let upd:=endPc entry
  let hard:=hardPc levels power goodEdit
  0<K ∧ d₀≤d ∧ 8*(widthD+1)≤d ∧ fallbackWidth≤d ∧ (C₀:ℝ)≤K ∧
  ∀ (k : ℕ),1≤k → ∀ (s : ℕ) (σ : List Op),RestrictedSeq k s σ →
    ∀ w : ℕ,d*Nat.clog 2 (s+maxLen k σ+maxWord σ+3)≤ w →
    let L:=Real.logb 2 s
    let F:=c^k*L^k/(Nat.factorial k : ℝ)
    let space:=K*s*F*L^e
    let sc:=s+patBound k σ
    let M:=patBound k σ+1
    let N:=σ.length
    (C₀:ℝ)*s≤ space ∧ 4≤K*L^e ∧ (overhead+4 : ℝ)≤(K*L^e)*F ∧
    ∃ (X E C : ℕ) (good : Set (ℕ→BitVec w)) (goodImage : (ℕ→BitVec w)→Image w),
      ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space ∧ overhead ≤ C ∧
      coinMeasure w goodᶜ≤ENNReal.ofReal ((s : ℝ)^(-b)) ∧ (∀η,Stable (goodImage η)) ∧
      (∀η z,Initialized levels power k s (observe (initConfig w [k,s])) (observe z) →
        z.coinPos=0 → goodImage η [] [] 0 z.mem) ∧
      (∀ η es ts coins m,goodImage η es ts coins m → (m flagCell).toNat=0) ∧
      ∀ η i o v,σ[i]?=some o →
        Invariant (combined (goodImage η) (η∉good) sc M X E N C) σ k entry i v →
        goodImage η (editHistory σ i) (textAt σ i) v.coinPos v.mem →
        LeReal (usedCells v+overhead) space ∧
        ∀ u,Handoff entry upd hard k i o (textAt σ i) space v u →
          (∀ κ P,o=.qry κ P → directCount k (textAt σ i).length P.length κ=none) →
          LeReal (usedCells u+gateTime) space ∧
          ∀ c',AfterGate u c' (slotPc levels power goodEdit o) →
            Step R η (Invariant (combined (goodImage η) (η∉good) sc M X E N C) σ k entry) (η∉good) (η∈good)
              (Reentry levels power goodEdit sc M X E N C k i σ o) i k (textAt σ i) o space
              (K*(F+queryCharge k σ i)*L^e-(overhead+4*charge k (textAt σ i).length o : ℝ)-gateTime) c'

/-- The good path as a handler contract after the gate. -/
def Spec : Prop :=
  ∃ c : ℝ,1<c ∧ ∃ e : ℕ,∀ b : ℝ,0<b →
    ∃ levels power : ℕ,∀ (d₀ C₀ : ℕ),0<C₀ →
      ∃ (goodEdit goodQuery : ℕ→Program) (K : ℝ) (d : ℕ),HandlerRealizes c e b levels power d₀ C₀ goodEdit goodQuery K d
end DynApproxIdx.Main.NativeGoodHandlerCoreFix


