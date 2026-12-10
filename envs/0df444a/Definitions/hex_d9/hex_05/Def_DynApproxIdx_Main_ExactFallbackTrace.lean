-- Prove2me | Definitions.hex_d9.hex_05.Def_DynApproxIdx_Main_ExactFallbackTrace
-- name    : DynApproxIdx_Main_ExactFallbackTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:31:23.698143+00:00
-- url     : https://prove2.me/theorems/d905a9b7-6d53-5bcb-a757-80563d3c274a
-- title:
--   Build a correct anchor transcript for exact fallback
-- statement:
--   An exact fallback answer has an abstract anchor transcript satisfying the unconditional output obligations on rejected random tapes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b5.hex_5d.Def_DynApproxIdx_Main_AnchorRAM

namespace DynApproxIdx.Main.ExactFallbackTrace

def center (m : ℕ) (A : Finset ℕ) (i : ℕ) := A.filter (fun a=>a/m=i)

def trace (m : ℕ) (A : Finset ℕ) : AnchorTrace :=
  ⟨1,1,fun _=>0,A.image (fun i=>(0,0,i)),fun r=>r.2.2,fun r=>{r.2.2},center m A⟩

def Spec := (∀ (k : ℕ) (P T : List ℕ) (κ : QKind),0 < P.length →
    ∃ (A : Finset ℕ) (τ : AnchorTrace),(A : Set ℕ)=queryPositions k P T κ ∧ AnchorGeometry k A τ ∧
      RecoveryGeometry T.length P.length A τ.seeds τ.raw ∧ ∀out,AnswerOK k P T out κ → TraceOutput T.length P.length κ τ out) ∧
  (∀ (R : DynBrooks.Program) (w : ℕ) (ω : ℕ→BitVec w) (k s : ℕ) (σ : List Op) (i : ℕ) (κ : QKind) (P : List ℕ)
    (success : Prop) (K F Lpow S : ℝ),0 < P.length → ¬success →
    (∀out,opOutput R ω [k,s] (σ.map Op.words) (i+1)=some out → AnswerOK k P (textAt σ i) out κ) →
    HardAnchorRun R ω k s σ i κ P success K F Lpow S)
end DynApproxIdx.Main.ExactFallbackTrace


