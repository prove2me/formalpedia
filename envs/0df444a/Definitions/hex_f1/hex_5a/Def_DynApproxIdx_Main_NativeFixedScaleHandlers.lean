-- Prove2me | Definitions.hex_f1.hex_5a.Def_DynApproxIdx_Main_NativeFixedScaleHandlers
-- name    : DynApproxIdx_Main_NativeFixedScaleHandlers
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:53:02.416202+00:00
-- url     : https://prove2.me/theorems/f15ab800-c874-5d62-8ceb-757a10a8efea
-- title:
--   The fixed-scale native edit and residual-query handler interface
-- statement:
--   Implement the two residual handlers of the initialized fixed-scale word RAM. The edit and residual query code share one frame-stable persistent image, the actual coin cursor, and one lifetime event. Prove the exact returned results and stepwise space on every tape, with the stated time budgets on the good event. Initialization, direct query answers, and operation assembly are proved separately.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3.2 and 8–9, and Appendix B. Native construction of the two residual operation handlers.

import Definitions.hex_fa.hex_93.Def_DynApproxIdx_Main_NativeBootFixedScaleInvariant

namespace DynApproxIdx.Main.NativeFixedScaleHandlers
open DynBrooks
open FixedScaleController (Initialized observe)
open FixedScaleDispatch (machine startPc endPc charge overhead widthD)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Stable Invariant)

/-- The residual exits of the assembled machine. Direct answers and initialization
are supplied by the dispatcher and do not enter these handlers. -/
structure Operations {w : ℕ} (R : Program) (η : ℕ→BitVec w) (I : ℕ→ Config w→Prop)
    (entry upd hard k i : ℕ) (o : Op) (T : List ℕ)
    (space budget : ℝ) (good : Prop) (v : Config w) : Prop where
  dispatchRoom : LeReal (usedCells v+overhead) space
  edit : (∀κ pat,o≠.qry κ pat) → ∀ u,Handoff entry upd hard k i o T space v u →
    RunHandler R η I i k T o space (budget-(overhead+4*charge k T.length o : ℝ)) good u
  query : ∀κ pat,o=.qry κ pat → directCount k T.length pat.length κ=none →
    ∀u,Handoff entry upd hard k i o T space v u →
    RunHandler R η I i k T o space (budget-(overhead+4*charge k T.length o : ℝ)) good u

def Realizes (c : ℝ) (e : ℕ) (b : ℝ) (levels power d₀ C₀ : ℕ)
    (updates queries : ℕ→Program) (K : ℝ) (d : ℕ) : Prop :=
  let R:=machine levels power updates queries
  let entry:=startPc levels power
  let upd:=endPc entry
  let hard:=upd+(updates upd).length
  0<K ∧ d₀≤d ∧ 8*(widthD+1)≤d ∧ (C₀:ℝ)≤K ∧
  ∀ (k : ℕ),1≤k → ∀ (s : ℕ) (σ : List Op),RestrictedSeq k s σ →
    ∀ w : ℕ,d*Nat.clog 2 (s+maxLen k σ+maxWord σ+3)≤ w →
    let L:=Real.logb 2 s
    let F:=c^k*L^k/(Nat.factorial k : ℝ)
    let space:=K*s*F*L^e
    (C₀:ℝ)*s≤ space ∧ 4≤K*L^e ∧ (overhead+4 : ℝ)≤(K*L^e)*F ∧
    ∃ (good : Set (ℕ→BitVec w)) (image : (ℕ→BitVec w)→Image w),
      coinMeasure w goodᶜ≤ENNReal.ofReal ((s : ℝ)^(-b)) ∧ (∀η,Stable (image η)) ∧
      (∀η z,Initialized levels power k s (observe (initConfig w [k,s])) (observe z) →
        z.coinPos=0 → image η [] [] 0 z.mem) ∧
      ∀ η i o v,σ[i]?=some o → Invariant (image η) σ k entry i v →
        Operations R η (Invariant (image η) σ k entry) entry upd hard k i o (textAt σ i)
          space (K*(F+queryCharge k σ i)*L^e) (η∈good) v

def UniformSupport : Prop :=
  ∃ c : ℝ,1<c ∧ ∃ e : ℕ,∀ b : ℝ,0<b →
    ∃ levels power : ℕ,∀ (d₀ C₀ : ℕ),0<C₀ →
      ∃ (updates queries : ℕ→Program) (K : ℝ) (d : ℕ),Realizes c e b levels power d₀ C₀ updates queries K d
end DynApproxIdx.Main.NativeFixedScaleHandlers


