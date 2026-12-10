-- Prove2me | Definitions.hex_02.hex_50.Def_DynApproxIdx_Main_NativeRawSearchSpace
-- name    : DynApproxIdx_Main_NativeRawSearchSpace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:40:26.37531+00:00
-- url     : https://prove2.me/theorems/02509a94-7fb7-5867-a7f5-7796b1204a39
-- title:
--   Bound the space of the exact raw query at every instruction
-- statement:
--   The exact search can enumerate arbitrary numbers of scripts and positions while writing to only eight reserved words outside the register bank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bd.hex_c1.Def_DynApproxIdx_Main_NativeRawSearch
import Definitions.hex_9b.hex_5a.Def_DynApproxIdx_Main_CommandStoreFrame

namespace DynApproxIdx.Main.NativeRawSearchSpace
open RangeTree.RAM
open NativeRawSearch (program Args work)
open NativeRawApproximateStart (Ready)

def workspace (tmp : ℕ) : Finset ℕ := Finset.Ico (tmp+20) (tmp+28)

def Spec : Prop :=
  ∀ (σ bits tmp a b k : ℕ) (P T : List ℕ) (κ : QKind) (s : NatState),
    128 ≤ tmp → tmp+28 < cap σ → k < cap σ → NativeApproximatePath.paths (ShortWindow.canEdit κ) k < cap σ →
    Ready (cap σ) tmp a b P T (ShortWindow.canEdit κ) s → Args s k P.length T.length (reportingKind κ) →
    (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ bits →
    ∀ (R : DynBrooks.Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : DynBrooks.Config bits),
      c.pc=pc → At R pc (program.emit.code pc) → Matches s (view c) →
      ∃ (t : ℕ) (out : List ℕ),t ≤ (program.emit.size+2)*work P.length T.length k κ ∧ AnswerOK k P T out κ ∧
        let d:=DynBrooks.run R η c t
        d.pc=pc+program.emit.size ∧ d.input=c.input ∧ d.output=c.output++out ∧
        (∀j<t,¬DynBrooks.IsCompleted R (DynBrooks.run R η c j)) ∧
        ∀j≤t,let u:=DynBrooks.run R η c j
          u.coinPos=c.coinPos ∧ (∀p,128 ≤ p → p ∉ workspace tmp → u.mem p=c.mem p) ∧ usedCells u ≤ usedCells c+136
end DynApproxIdx.Main.NativeRawSearchSpace


