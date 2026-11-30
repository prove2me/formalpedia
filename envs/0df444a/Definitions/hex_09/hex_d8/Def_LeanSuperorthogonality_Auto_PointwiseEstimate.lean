-- Prove2me | Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
-- name    : LeanSuperorthogonality_Auto_PointwiseEstimate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:34:46.715609+00:00
-- url     : https://prove2.me/theorems/09d89ba7-0f4b-5fb0-bb8c-3672446b85c1
-- title:
--   Pointwise Estimate
-- statement:
--   Definitions and structural lemmas for Pointwise Estimate, from Joris Roos (roos-j/lean-superorthogonality; see pinned Apache-2.0 LICENSE and source headers)'s pinned Superorthogonality and sharp L^4 cone square-function estimates development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/PointwiseEstimate.lean

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
namespace Superorthogonal
open MeasureTheory Nat Set
open GPRY
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*} [Countable ι]
local instance _p2m_local_instance_b52d4524cc_25 : MeasurableSpace ι := ⊤
local instance _p2m_local_instance_b52d4524cc_26 : MeasureSpace ι where
  volume := Measure.count
section PointwiseEstimate
variable {k : ℕ}
namespace Auto
abbrev pointwiseConstant (k : ℕ) : ENNReal :=
  ((k)! - 1 : ENNReal)
abbrev pointwiseBound (hk : 2 ≤ k) (a : Fin k → ι → ℂ) : ENNReal :=
  pointwiseConstant k * (B hk a) ^ 2 * (max (A hk a) (B hk a)) ^ (k - 2)
abbrev normalizedPointwiseBound (hk : 2 ≤ k) (a : Fin k → ι → ℂ) :
    ENNReal :=
  pointwiseConstant k * (max 1 (A hk a)) ^ (k - 2)
abbrev initFamily {k : ℕ} (a : Fin (k + 1) → ι → ℂ) :
    Fin k → ι → ℂ :=
  fun i ↦ a (Fin.castSucc i)
abbrev collisionFamily {k : ℕ} (a : Fin (k + 1) → ι → ℂ) (i : Fin k) :
    Fin k → ι → ℂ :=
  Function.update (initFamily a) i
    (fun j ↦ a (Fin.castSucc i) j * a (Fin.last k) j)
abbrev rescaleFamily (hk : 2 ≤ k) (a : Fin k → ι → ℂ) :
    Fin k → ι → ℂ :=
  fun i ↦ ((B hk a).toReal : ℂ)⁻¹ • a i
end Auto
end PointwiseEstimate
end Superorthogonal


