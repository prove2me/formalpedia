-- Prove2me | Definitions.hex_29.hex_3d.Def_DynApproxIdx_Main_NativeSnapshotFallback
-- name    : DynApproxIdx_Main_NativeSnapshotFallback
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:41:53.378831+00:00
-- url     : https://prove2.me/theorems/293d6798-9b69-5429-8988-ef2eb407c245
-- title:
--   Run exact fallback from a live canonical text tree
-- statement:
--   A single fixed RAM fragment reads the live text into a reserved array and writes an exact query answer. The composition provides an instruction-prefix space bound and uses no random words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_12.hex_92.Def_DynApproxIdx_Main_NativeRawSnapshot
import Definitions.hex_02.hex_50.Def_DynApproxIdx_Main_NativeRawSearchSpace

namespace DynApproxIdx.Main.NativeSnapshotFallback
open RangeTree.RAM
open NativeRawSearch (Args)
open NativeNumericFormation (wordsAt)
open NativeRawSnapshot (Source)
open NativeApproximatePath (paths)

def program := Cmd.seq NativeRawSnapshot.program NativeRawSearch.program

def snapshotTime (x : Option SignatureArena.Bin) (t : ℕ) :=
  (NativeRawSnapshot.program.emit.size+2)*NativeRawSnapshot.work x t


structure Input (R B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (P T : List ℕ) (κ : QKind) (s : NatState) : Prop where
  source : Source R B top root inv b x names T s
  args : Args s k P.length T.length (reportingKind κ)
  temp : s.mem 37=tmp
  patternBase : s.mem 16=a
  mode : s.mem 31=(if ShortWindow.canEdit κ then 1 else 0)
  firstLow : 128 ≤ a
  firstHigh : a+P.length ≤ b
  imageHigh : b+T.length ≤ tmp
  workspace : tmp+28 < R
  creditFit : k < R
  scriptFit : paths (ShortWindow.canEdit κ) k < R
  patternLetters : ∀j∈P,j < R
  patternWords : wordsAt s.mem a P

def Spec : Prop :=
  ∀ (σ bits B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (P T : List ℕ) (κ : QKind) (s : NatState),
    Input (cap σ) B top root inv a b tmp k x names P T κ s → (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ bits →
    ∀ (R : DynBrooks.Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : DynBrooks.Config bits),
      c.pc=pc → At R pc (program.emit.code pc) → Matches s (view c) →
      ∃ (t : ℕ) (out : List ℕ),t ≤ snapshotTime x T.length+(NativeRawSearch.program.emit.size+2)*NativeRawSearch.work P.length T.length k κ ∧
        AnswerOK k P T out κ ∧ let d:=DynBrooks.run R η c t
        d.pc=pc+program.emit.size ∧ d.input=c.input ∧ d.output=c.output++out ∧
        (∀j<t,¬DynBrooks.IsCompleted R (DynBrooks.run R η c j)) ∧
        ∀j≤t,(DynBrooks.run R η c j).coinPos=c.coinPos ∧
          usedCells (DynBrooks.run R η c j)≤usedCells c+(snapshotTime x T.length+136 : ℕ)
end DynApproxIdx.Main.NativeSnapshotFallback


