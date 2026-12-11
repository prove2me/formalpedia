-- Prove2me | Definitions.hex_15.hex_d1.Def_DynApproxIdx_Main_NativeRestrictedTrace
-- name    : DynApproxIdx_Main_NativeRestrictedTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:48:36.727092+00:00
-- url     : https://prove2.me/theorems/15d1d3e3-79c0-5954-8b9f-577073221d87
-- title:
--   Lift a verified online word-RAM invariant to the restricted index contract
-- statement:
--   Initialization and each completed native operation establish the exact public trace, finite time on every tape, all-prefix space bounds, and one probability bound covering the entire workload.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex

namespace DynApproxIdx.Main.NativeRestrictedTrace
open DynBrooks

structure Trace (R : Program) {w : ℕ} (ω : ℕ → BitVec w) (c d : Config w) (S : ℝ) (t : ℕ) : Prop where
  completion : complete R ω c=some d
  time : DynBrooks.time R ω c=(t : ℕ∞)
  space : ∀j≤t,LeReal (usedCells (DynBrooks.run R ω c j)) S

def OperationResult (k : ℕ) (T : List ℕ) (o : Op) (out : List ℕ) : Prop :=
  match o with
  | .qry κ P => AnswerOK k P T out κ
  | _ => True

def MachineContract (c : ℝ) (e : ℕ) (b : ℝ) (R : Program) (K : ℝ) (d : ℕ) : Prop :=
  0<K ∧ ∀ (k : ℕ),1≤k  →  ∀ (s : ℕ) (σ : List Op),RestrictedSeq k s σ  → 
    ∀ w : ℕ,d*Nat.clog 2 (s+maxLen k σ+maxWord σ+3)≤w  → 
    let L:=Real.logb 2 s
    let F:=c^k*L^k/(Nat.factorial k : ℝ)
    let S:=K*s*F*L^e
    ∃ (good : Set (ℕ → BitVec w)) (I : (ℕ → BitVec w) → ℕ → Config w → Prop),
      coinMeasure w goodᶜ≤ENNReal.ofReal ((s : ℝ)^(-b)) ∧
      (∀ω,∃ (t : ℕ) (d : Config w),Trace R ω (initConfig w [k,s]) d S t ∧
        I ω 0 d ∧ (ω∈good  →  (t : ℝ)≤K*s)) ∧
      ∀ ω i o c, σ[i]?=some o  →  I ω i c  → 
        ∃ (t : ℕ) (d : Config w) (out : List ℕ),Trace R ω (feed c o.words) d S t ∧
          I ω (i+1) d ∧ d.output=c.output++out ∧ OperationResult k (textAt σ i) o out ∧
          (ω∈good  →  (t : ℝ)≤K*(F+queryCharge k σ i)*L^e)

def Spec : Prop :=
  ∀ c e b R K d,MachineContract c e b R K d  →  RestrictedIndex c e b R K d
end DynApproxIdx.Main.NativeRestrictedTrace


