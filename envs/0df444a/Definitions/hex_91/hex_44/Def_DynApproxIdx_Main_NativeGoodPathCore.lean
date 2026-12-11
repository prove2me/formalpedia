-- Prove2me | Definitions.hex_91.hex_44.Def_DynApproxIdx_Main_NativeGoodPathCore
-- name    : DynApproxIdx_Main_NativeGoodPathCore
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T09:34:10.055021+00:00
-- url     : https://prove2.me/theorems/914471fd-95e8-599f-8365-2797d6e53ce2
-- title:
--   Good path of the fixed-scale machine with fixed fallback parameters
-- statement:
--   The good path of the fixed-scale machine with the fallback scale s+maxLen+maxWord, length bound maxLen+maxWord+1 and operation bound |σ| fixed: good-path handlers, a good event, a stable good-mode image established by initialization, handover parameters X, E, C within the space, and the operation contract from every good-mode state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; the successful (good) path of Sections 3 and 9.

import Definitions.hex_c5.hex_64.Def_DynApproxIdx_Main_NativeGoodPathSupport
import Definitions.hex_00.hex_9b.Def_DynApproxIdx_Main_NativeFallbackFits

namespace DynApproxIdx.Main.NativeGoodPathCore
open DynBrooks
open FixedScaleController (Initialized observe)
open FixedScaleDispatch (startPc endPc overhead widthD)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeFixedScaleHandlers (Operations)
open NativeFallbackQueryOperation (machineOf hardPc)
open NativeGoodPathSupport (combined)
open NativeFallbackFits (fallbackWidth)

/-- `GoodRealizes` with the fallback scale `s+maxLen+maxWord`, length bound `maxLen+maxWord+1`
and operation bound `|σ|` fixed, so that every operation fits the fallback mode once
`fallbackWidth ≤ d`. -/
def CoreRealizes (c : ℝ) (e : ℕ) (b : ℝ) (levels power d₀ C₀ : ℕ)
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
    let sc:=s+maxLen k σ+maxWord σ
    let M:=maxLen k σ+maxWord σ+1
    let N:=σ.length
    (C₀:ℝ)*s≤ space ∧ 4≤K*L^e ∧ (overhead+4 : ℝ)≤(K*L^e)*F ∧
    ∃ (X E C : ℕ) (good : Set (ℕ→BitVec w)) (goodImage : (ℕ→BitVec w)→Image w),
      ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space ∧ overhead ≤ C ∧
      coinMeasure w goodᶜ≤ENNReal.ofReal ((s : ℝ)^(-b)) ∧ (∀η,Stable (goodImage η)) ∧
      (∀η z,Initialized levels power k s (observe (initConfig w [k,s])) (observe z) →
        z.coinPos=0 → goodImage η [] [] 0 z.mem) ∧
      ∀ η i o v,σ[i]?=some o →
        Invariant (combined (goodImage η) (η∉good) sc M X E N C) σ k entry i v →
        goodImage η (editHistory σ i) (textAt σ i) v.coinPos v.mem →
        Operations R η (Invariant (combined (goodImage η) (η∉good) sc M X E N C) σ k entry) entry upd hard k i o
          (textAt σ i) space (K*(F+queryCharge k σ i)*L^e) (η∈good) v

/-- The good path with the fallback parameters of `NativeFallbackFits`. -/
def Spec : Prop :=
  ∃ c : ℝ,1<c ∧ ∃ e : ℕ,∀ b : ℝ,0<b →
    ∃ levels power : ℕ,∀ (d₀ C₀ : ℕ),0<C₀ →
      ∃ (goodEdit goodQuery : ℕ→Program) (K : ℝ) (d : ℕ),CoreRealizes c e b levels power d₀ C₀ goodEdit goodQuery K d
end DynApproxIdx.Main.NativeGoodPathCore


