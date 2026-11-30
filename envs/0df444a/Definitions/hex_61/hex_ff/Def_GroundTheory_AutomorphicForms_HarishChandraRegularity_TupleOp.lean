-- Prove2me | Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
-- name    : GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:00:07.932812+00:00
-- url     : https://prove2.me/theorems/61fffded-9649-4e91-ab5d-d4ba70911a28
-- title:
--   Tuple Op
-- statement:
--   Definitions and structural lemmas for Tuple Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
def tupleOp (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) (u : 𝔼 → ℂ) (x : 𝔼) : ℂ :=
  ∑ k ∈ range (m + 1), ∑ J : Fin k → Fin n, a k J x * pdT J u x
def tupleSymbol (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) (x ξ : 𝔼) : ℂ :=
  ∑ J : Fin m → Fin n, a m J x * ∏ l, ((ξ (J l) : ℝ) : ℂ)
def vfOp (c : 𝔼 → 𝔼) (u : 𝔼 → ℂ) (x : 𝔼) : ℂ := fderiv ℝ u x (c x)
def idCoeff : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ := fun k _ _ => if k = 0 then 1 else 0
def raiseCoeff (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) :
    (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ :=
  fun k J x => if k ≤ m then a k J x else 0
def shiftCoeff (c : 𝔼 → 𝔼) (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) :
    (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ
  | 0, _, _ => 0
  | k + 1, J, x => if k ≤ m then ((c x (J 0) : ℝ) : ℂ) * a k (Fin.tail J) x else 0
def vfCoeff (c : 𝔼 → 𝔼) (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) :
    (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ :=
  raiseCoeff m (fun k J x => fderiv ℝ (a k J) x (c x)) + shiftCoeff c m a
def dList : List 𝔼 → (𝔼 → ℂ) → 𝔼 → ℂ
  | [], f => f
  | a :: L, f => fun x => fderiv ℝ (dList L f) x a
def tupleCount {k : ℕ} (J : Fin k → Fin n) : Fin n → ℕ :=
  fun i => (univ.filter fun l => J l = i).card
end
end GroundTheory.Automorphic.Sobolev


