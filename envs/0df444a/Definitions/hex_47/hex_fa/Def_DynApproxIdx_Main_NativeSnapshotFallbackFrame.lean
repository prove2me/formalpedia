-- Prove2me | Definitions.hex_47.hex_fa.Def_DynApproxIdx_Main_NativeSnapshotFallbackFrame
-- name    : DynApproxIdx_Main_NativeSnapshotFallbackFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:48:05.135981+00:00
-- url     : https://prove2.me/theorems/47fa839d-c18e-58e3-a031-8920f085513c
-- title:
--   Preserve the live heap through exact snapshot fallback
-- statement:
--   The compiled fallback answers all query kinds exactly. Its final changes are confined to the raw text array and eight scratch words above the low machine registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_29.hex_3d.Def_DynApproxIdx_Main_NativeSnapshotFallback

namespace DynApproxIdx.Main.NativeSnapshotFallbackFrame
open RangeTree.RAM
open NativeSnapshotFallback (program Input snapshotTime)

def Spec : Prop :=
  ∀ (σ bits B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (P T : List ℕ) (κ : QKind) (s : NatState),
    Input (cap σ) B top root inv a b tmp k x names P T κ s → (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ bits →
    ∀ (R : DynBrooks.Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : DynBrooks.Config bits),
      c.pc=pc → At R pc (program.emit.code pc) → Matches s (view c) →
      ∃ (t : ℕ) (out : List ℕ),t ≤ snapshotTime x T.length+(NativeRawSearch.program.emit.size+2)*NativeRawSearch.work P.length T.length k κ ∧
        AnswerOK k P T out κ ∧ let d:=DynBrooks.run R η c t
        d.pc=pc+program.emit.size ∧ d.input=c.input ∧ d.output=c.output++out ∧
        (∀j,128 ≤ j → (j < b ∨ b+T.length ≤ j) → j∉NativeRawSearchSpace.workspace tmp → d.mem j=c.mem j) ∧
        (∀j<t,¬DynBrooks.IsCompleted R (DynBrooks.run R η c j)) ∧
        ∀j≤t,(DynBrooks.run R η c j).coinPos=c.coinPos ∧
          usedCells (DynBrooks.run R η c j)≤usedCells c+(snapshotTime x T.length+136 : ℕ)
end DynApproxIdx.Main.NativeSnapshotFallbackFrame


