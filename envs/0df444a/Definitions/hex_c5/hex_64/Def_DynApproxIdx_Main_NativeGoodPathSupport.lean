-- Prove2me | Definitions.hex_c5.hex_64.Def_DynApproxIdx_Main_NativeGoodPathSupport
-- name    : DynApproxIdx_Main_NativeGoodPathSupport
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T09:32:58.279954+00:00
-- url     : https://prove2.me/theorems/c564140a-d761-51bd-86a3-2b0ddeb443ae
-- title:
--   Good path of the fixed-scale machine with installed fallback
-- statement:
--   The good path of the fixed-scale machine: there are good-path edit and query handlers such that the machine with the installed fallback mode has a good event of probability at least 1-s^(-b), a stable good-mode image established by initialization, fallback parameters that fit every operation and the space, and the operation contract from every good-mode state, where the next state may be in the good mode or, off the good event, in the edit-indexed fallback image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; the successful (good) path of Sections 3 and 9.

import Definitions.hex_3e.hex_93.Def_DynApproxIdx_Main_NativeFallbackLedgerOperations

namespace DynApproxIdx.Main.NativeGoodPathSupport
open DynBrooks
open FixedScaleController (Initialized observe)
open FixedScaleDispatch (startPc endPc overhead widthD)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeFixedScaleHandlers (Operations)
open NativeFallbackImage (Fits)
open NativeFallbackLedger (FallbackAt)
open NativeFallbackQueryOperation (machineOf hardPc)

/-- The image of the installed machine: the good-mode image, or, off the good event, the
fallback image after the edits so far. -/
def combined {w : ℕ} (goodImage : Image w) (bad : Prop) (sc M X E N C : ℕ) : Image w :=
  fun es ts coins m=>goodImage es ts coins m ∨ (bad ∧ FallbackAt sc M X E N C es.length ts m)

/-- The leaf's `Realizes` for the installed machine with good-path handlers `goodEdit` and
`goodQuery`, where the fallback branch of the image is fixed to the edit-indexed fallback image
and the operation contract is required only from good-mode states. The fallback parameters
must fit every operation and leave room in the space. -/
def GoodRealizes (c : ℝ) (e : ℕ) (b : ℝ) (levels power d₀ C₀ : ℕ)
    (goodEdit goodQuery : ℕ→Program) (K : ℝ) (d : ℕ) : Prop :=
  let R:=machineOf levels power goodEdit goodQuery
  let entry:=startPc levels power
  let upd:=endPc entry
  let hard:=hardPc levels power goodEdit
  0<K ∧ d₀≤d ∧ 8*(widthD+1)≤d ∧ (C₀:ℝ)≤K ∧
  ∀ (k : ℕ),1≤k → ∀ (s : ℕ) (σ : List Op),RestrictedSeq k s σ →
    ∀ w : ℕ,d*Nat.clog 2 (s+maxLen k σ+maxWord σ+3)≤ w →
    let L:=Real.logb 2 s
    let F:=c^k*L^k/(Nat.factorial k : ℝ)
    let space:=K*s*F*L^e
    (C₀:ℝ)*s≤ space ∧ 4≤K*L^e ∧ (overhead+4 : ℝ)≤(K*L^e)*F ∧
    ∃ (sc M X E N C : ℕ) (good : Set (ℕ→BitVec w)) (goodImage : (ℕ→BitVec w)→Image w),
      (∀ i o,σ[i]?=some o → Fits sc w M N k σ i o) ∧
      ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space ∧ overhead ≤ C ∧
      coinMeasure w goodᶜ≤ENNReal.ofReal ((s : ℝ)^(-b)) ∧ (∀η,Stable (goodImage η)) ∧
      (∀η z,Initialized levels power k s (observe (initConfig w [k,s])) (observe z) →
        z.coinPos=0 → goodImage η [] [] 0 z.mem) ∧
      ∀ η i o v,σ[i]?=some o →
        Invariant (combined (goodImage η) (η∉good) sc M X E N C) σ k entry i v →
        goodImage η (editHistory σ i) (textAt σ i) v.coinPos v.mem →
        Operations R η (Invariant (combined (goodImage η) (η∉good) sc M X E N C) σ k entry) entry upd hard k i o
          (textAt σ i) space (K*(F+queryCharge k σ i)*L^e) (η∈good) v

/-- The good path of the fixed-scale machine: the same uniform support as the leaf, with the
fallback mode already provided. -/
def Spec : Prop :=
  ∃ c : ℝ,1<c ∧ ∃ e : ℕ,∀ b : ℝ,0<b →
    ∃ levels power : ℕ,∀ (d₀ C₀ : ℕ),0<C₀ →
      ∃ (goodEdit goodQuery : ℕ→Program) (K : ℝ) (d : ℕ),GoodRealizes c e b levels power d₀ C₀ goodEdit goodQuery K d
end DynApproxIdx.Main.NativeGoodPathSupport


