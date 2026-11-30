-- Prove2me | Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
-- name    : LeanSuperorthogonality_Auto_MainTheorem
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:41:17.469883+00:00
-- url     : https://prove2.me/theorems/9ac0dce7-d207-5381-a00f-ac807305c2b4
-- title:
--   Main Theorem
-- statement:
--   Definitions and structural lemmas for Main Theorem, from Joris Roos (roos-j/lean-superorthogonality; see pinned Apache-2.0 LICENSE and source headers)'s pinned Superorthogonality and sharp L^4 cone square-function estimates development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/MainTheorem.lean

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
namespace Superorthogonal
open MeasureTheory Nat Set
open GPRY
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*}
variable {r : ℕ}
namespace Auto
abbrev pointwiseFamily (f : ι → α → ℂ) (r : ℕ) (x : α) :
    Fin (2 * r) → ι → ℂ :=
  fun i j ↦ if i < r then f j x else star (f j x)
def sqtail (f : ι → α → ℂ) (s : Finset ι) (x : α) : ℝ :=
  ((∑' i : {j // j ∉ s}, ‖f i x‖ ^ 2) ^ (2 : ℝ)⁻¹)
omit [MeasurableSpace α] in
def finsetComplSubtypeEquiv (s : Finset ι) :
    {j // j ∉ s} ≃ {j // j ∈ {k : ι | k ∉ s}} where
  toFun i := ⟨i, by simpa only [Set.mem_setOf_eq] using i.2⟩
  invFun i := ⟨i, by simpa only [Set.mem_setOf_eq] using i.2⟩
  left_inv i := by ext; rfl
  right_inv i := by ext; rfl
end Auto
end Superorthogonal
end


