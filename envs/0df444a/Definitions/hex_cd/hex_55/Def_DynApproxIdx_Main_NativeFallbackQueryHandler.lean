-- Prove2me | Definitions.hex_cd.hex_55.Def_DynApproxIdx_Main_NativeFallbackQueryHandler
-- name    : DynApproxIdx_Main_NativeFallbackQueryHandler
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:51:52.641429+00:00
-- url     : https://prove2.me/theorems/cd553186-987d-5e4e-986a-957d6d4d9d12
-- title:
--   Execute a complete exact hard-query fallback after reading its raw input
-- statement:
--   The native handler consumes the actual pattern, decodes its mode, snapshots the live text and reports an exact answer. It preserves all heap outside the designated raw arrays and scratch.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0d.hex_2b.Def_DynApproxIdx_Main_NativeFallbackQueryInput
import Definitions.hex_47.hex_fa.Def_DynApproxIdx_Main_NativeSnapshotFallbackFrame

namespace DynApproxIdx.Main.NativeFallbackQueryHandler
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args)
open NativeSnapshotFallback (snapshotTime)

def ingressTime (frame n : ℕ) := ((NativeFallbackQueryInput.program frame).emit.size+2)*(4*n+13)
def program (frame : ℕ) := Cmd.seq (NativeFallbackQueryInput.program frame) NativeSnapshotFallback.program

structure Input (R frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState) : Prop where
  read : NativeFallbackQueryInput.Input R frame a b tmp root inv k T.length κ P tail s
  snapshot : ∀u,Args u k P.length T.length (reportingKind κ) → u.mem 16=a → u.mem 17=b → u.mem 37=tmp →
    u.mem 40=root → u.mem 48=inv → u.mem 31=(if ShortWindow.canEdit κ then 1 else 0) →
    wordsAt u.mem a P → (∀j,j∉NativeFallbackQueryInput.scratch → (j < a ∨ a+P.length≤j) → u.mem j=s.mem j) →
    NativeSnapshotFallback.Input R B top root inv a b tmp k x names P T κ u

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (P T tail : List ℕ) (κ : QKind) (s : NatState),
    Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
    (8*((program frame).degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (R : DynBrooks.Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : DynBrooks.Config bits),
      c.pc=pc → At R pc ((program frame).emit.code pc) → Matches s (view c) →
      ∃ (t : ℕ) (out : List ℕ),t ≤ ingressTime frame P.length+snapshotTime x T.length+
          (NativeRawSearch.program.emit.size+2)*NativeRawSearch.work P.length T.length k κ ∧
        AnswerOK k P T out κ ∧ let d:=DynBrooks.run R η c t
        d.pc=pc+(program frame).emit.size ∧ d.input=tail ∧ d.output=c.output++out ∧
        (∀j,128 ≤ j → (j < a ∨ a+P.length≤j) → (j < b ∨ b+T.length ≤ j) →
          j∉NativeRawSearchSpace.workspace tmp → d.mem j=c.mem j) ∧
        (∀j<t,¬DynBrooks.IsCompleted R (DynBrooks.run R η c j)) ∧
        ∀j≤t,(DynBrooks.run R η c j).coinPos=c.coinPos ∧
          usedCells (DynBrooks.run R η c j)≤usedCells c+(ingressTime frame P.length+snapshotTime x T.length+136 : ℕ)
end DynApproxIdx.Main.NativeFallbackQueryHandler


