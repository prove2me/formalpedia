-- Prove2me | Definitions.hex_90.hex_87.Def_DynApproxIdx_Main_LocalWindowHandlers
-- name    : DynApproxIdx_Main_LocalWindowHandlers
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-15T22:23:40.272677+00:00
-- url     : https://prove2.me/theorems/90878b59-03b5-55cc-bcda-52818e06c521
-- title:
--   Per-operation failure and resource bounds for fixed-scale window handlers
-- statement:
--   A local resource specification for the installed update and residual-query handlers. For a restricted sequence of $N$ operations at scale $s$, write $L=\log_2 s$ and $F=c^k L^k/k!$. Each operation $i$ gets an exceptional set $D_i$ of tapes, uniform over its admissible entry states. With $q_i$ the query charge, the time bound outside $D_i$ and the space bound on every tape are
--
--   $$
--   T_i=A(F+q_i)L^e,\qquad S=A s F L^e,\qquad \Pr(D_i)\le s^{-a}.
--   $$
--
--   The local time starts after dispatch and the gate. The ledger accounts for the initial allowance, per-edit growth and transient work. A separate argument reserves both length-bounded windows. On exceptional tapes the handler still has to answer correctly or return to the fallback routine without output. This interface lets a handler analysis treat one operation at a time.
-- source:
--   Local intermediate contract for DynApproxIdx.Main.native_good_handler_core_window (https://prove2.me/theorems/56570d77-990e-57d7-8353-57ab926a2e25), specifically NativeGoodHandlerCoreWindow.HandlerRealizes and Step, definition 94ee1c65-c8c9-5d75-ae21-6d29513eec39. The restricted sequence is Definition 3.3, §3.2 of P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing. The per-operation formulation is an auxiliary condition for this reduction.

import Definitions.hex_94.hex_ee.Def_DynApproxIdx_Main_NativeGoodHandlerCoreWindow

namespace DynApproxIdx.Main.LocalWindowHandlers

open DynBrooks
open FixedScaleController (Initialized observe)
open FixedScaleDispatch (startPc endPc overhead Result)
open NativeRejectedHardQuery (flagCell)
open NativeDirectFixedScaleInvariant (Image Stable Invariant)
open NativeFallbackQueryOperation (machineOf hardPc)
open NativeGoodPathSupport (combined)
open NativeGoodHandlerCoreWindow (AfterGate slotPc Reentry Step)

/-- Each operation has its own exceptional set of tapes, uniform over the possible
entries to that operation. Charge just the handler, the live state, and the ledger.
The dispatcher, gate and two reserved windows are accounted for separately. -/
def Local (c : ℝ) (e : ℕ) (a : ℝ) (levels power : ℕ)
    (edit query : ℕ → Program) (A : ℝ) (d : ℕ) : Prop :=
  let R := machineOf levels power edit query
  let entry := startPc levels power
  let upd := endPc entry
  let hard := hardPc levels power edit
  0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ →
    ∀ w : ℕ, d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
    let L := Real.logb 2 s
    let F := c^k * L^k / (Nat.factorial k : ℝ)
    let space := A * s * F * L^e
    let sc := s + maxLen k σ + maxWord σ
    let M := maxLen k σ + k + 1
    let N := σ.length
    ∃ (X E C : ℕ) (fault : ℕ → Set (ℕ → BitVec w)) (img : (ℕ → BitVec w) → Image w),
      ((X + N*E + C : ℕ) : ℝ) ≤ space ∧ overhead ≤ C ∧
      (∀ i < N, coinMeasure w (fault i) ≤ ENNReal.ofReal ((s : ℝ)^(-a))) ∧
      (∀ η, Stable (img η)) ∧
      (∀ η z, Initialized levels power k s (observe (initConfig w [k,s])) (observe z) →
        z.coinPos = 0 → img η [] [] 0 z.mem) ∧
      (∀ η es ts coins m, img η es ts coins m → (m flagCell).toNat = 0) ∧
      ∀ η i o v, σ[i]? = some o → Invariant (img η) σ k entry i v →
        LeReal (usedCells v) space ∧
        ∀ u, Result entry upd hard o k i (textAt σ i) [] (feed v o.words) u →
          u.coinPos = v.coinPos →
          (∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none) →
          ∀ z, AfterGate u z (slotPc levels power edit o) →
            Step R η (Invariant (combined (img η) (η ∈ fault i) sc M X E N C) σ k entry)
              (η ∈ fault i) (η ∉ fault i)
              (Reentry levels power edit sc M X E N C k i σ o) i k (textAt σ i) o space
              (A * (F + queryCharge k σ i) * L^e) z

/-- One pair of handlers for each requested local tail exponent. -/
def Spec : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ a : ℝ, 0 < a →
    ∃ (levels power : ℕ) (edit query : ℕ → Program) (A : ℝ) (d : ℕ),
      Local c e a levels power edit query A d

end DynApproxIdx.Main.LocalWindowHandlers


