-- Prove2me | Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
-- name    : PiBaseB_ClearedMinor
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:07:26.192633+00:00
-- url     : https://prove2.me/theorems/3b2989b2-a25d-5f20-aaad-24d06d9ff650
-- title:
--   The cleared minor and its weighted row expansion
-- statement:
--   These definitions give the square matrix after clearing its denominators, the scalar and vector assigned to each label, and the costs used to compare the determinant with the arithmetic weight budget.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedMinor.lean

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_c7.hex_6e.Def_PiBaseB_ClearedRows
open scoped BigOperators
open OAI.PiExponent
open PiNormality.ClearedRows
open InterpolationMatrix MatrixArithmetic

namespace PiNormality.ClearedMinor

noncomputable section

abbrev Label {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H : ℝ) :=
  Fin K × ↥(labels w H) × Fin (⌊H / w0⌋₊ + 1)

/-- Scaled matrix whose entries are the Gaussian integers in the OAI proof. -/
def clearedMatrix {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    Matrix (Row K v0 θ (logWeights q) H) (Row K v0 θ (logWeights q) H) ℂ :=
  fun ρ σ =>
    (denominator q (fun i => truncationOrders q F v0 i - 1) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ)

def labelCost {m K : ℕ} {w0 H : ℝ} {w : Fin m → ℝ} (n : Fin m → ℕ)
    (t : Label K w w0 H) : ℕ := cost n t.2.1.1

def rowOffset {m K : ℕ} {v0 θ H : ℝ} {w : Fin m → ℝ} (n : Fin m → ℕ)
    (ρ : Row K v0 θ w H) : ℕ := cost n (fun i => ρ.2.1 i.succ)

/-- Integer scalar attached to a paper row and label, before embedding into the Gaussian integers. -/
def labelScalar {m K : ℕ} {w0 v0 θ F H : ℝ} (q : Fin m → ℕ)
    (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H) : ℂ :=
  if t.1 = ρ.1 then clearedScalar (truncationOrders q F v0)
    (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ) (ρ.2.1 0)
    t.2.1.1 t.2.2.val else 0

/-- Gaussian-integer vector indexed by selected columns. -/
def labelVector {m K : ℕ} {w0 v0 θ H : ℝ} {w : Fin m → ℝ} (p : Fin m → ℤ)
    (selection : Row K v0 θ w H → Column w0 w H) (t : Label K w w0 H)
    (σ : Row K v0 θ w H) : ℂ :=
  vectorCoordinate p t.1.val t.2.1.1 t.2.2.val
    ((selection σ).1 0) (fun i => (selection σ).1 i.succ)

/-- A tag is cheap when its multi-index lies in the smaller simplex. -/
def cheap {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) : Finset (Label K w w0 H) :=
  Finset.univ.filter (fun t => t.2.1.1 ∈ labels w U)

end
end PiNormality.ClearedMinor


