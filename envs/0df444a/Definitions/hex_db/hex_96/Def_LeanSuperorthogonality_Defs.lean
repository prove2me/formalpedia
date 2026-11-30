-- Prove2me | Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
-- name    : LeanSuperorthogonality_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:28:15.927388+00:00
-- url     : https://prove2.me/theorems/db96f336-daee-544e-a856-6463ed84c181
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Joris Roos (roos-j/lean-superorthogonality; see pinned Apache-2.0 LICENSE and source headers)'s pinned Superorthogonality and sharp L^4 cone square-function estimates development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Defs.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
namespace Superorthogonal
open MeasureTheory Nat Set Complex
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*} [Countable ι]
local instance _p2m_local_instance_2824193000_25 : MeasurableSpace ι := ⊤
local instance _p2m_local_instance_2824193000_26 : MeasureSpace ι where
  volume := Measure.count
@[inherit_doc EuclideanSpace]
scoped notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)
variable {r : ℕ}
def all_distinct (k : ℕ) (j : Fin k → ι) := ∀ i i', i ≠ i' → j i ≠ j i'
abbrev cprod (f : ι → α → ℂ) {r : ℕ} (j : Fin (2 * r) → ι) :=
  fun x ↦ ∏ i : Fin (2 * r), if i < r then f (j i) x else star (f (j i) x)
structure TypeIVSuperorthogonal (f : ι → α → ℂ) (r : ℕ) : Prop where
  measurable : ∀ j, Measurable (f j)
  integrable_cprod : ∀ j : Fin (2 * r) → ι, all_distinct (2 * r) j → Integrable (cprod f j) μ
  superorthogonal : ∀ j : Fin (2 * r) → ι, all_distinct (2 * r) j → ∫ x, cprod f j x ∂μ = 0
def sqfct (f : ι → α → ℂ) (x : α) := (∑' j, ‖f j x‖ ^ 2) ^ (2 : ℝ)⁻¹
namespace CDW
variable [LinearOrder ι]
structure Superorthogonal (f : ι → α → ℂ) : Prop where
  measurable : ∀ j, Measurable (f j)
  integrable : ∀ i j k l, i < j → j < k → k < l →
    Integrable (fun x ↦ f i x * f j x * conj (f k x) * conj (f l x)) μ ∧
    Integrable (fun x ↦ f i x * f l x * conj (f j x) * conj (f k x)) μ
  superorthogonal : ∀ i j k l, i < j → j < k → k < l →
    ∫ x, f i x * f j x * conj (f k x) * conj (f l x) ∂μ = 0 ∧
    ∫ x, f i x * f l x * conj (f j x) * conj (f k x) ∂μ = 0
def conic_sector {N : ℕ} (j : Fin N) : Set ℝ^3 :=
  { ξ | ∃ r t u : ℝ, r ∈ Icc 1 2 ∧ t ∈ Icc (j / (N : ℝ)) ((j + 1) / (N : ℝ)) ∧
    |u| ≤ (N : ℝ) ^ (-2 : ℤ) ∧ ξ 0 = r ∧ ξ 1 = r * t ∧ ξ 2 = r * t ^ 2 + u }
end CDW
namespace GPRY
section PointwiseEstimate
abbrev s (a : ι → ℂ) := ∑' j, a j
abbrev set_all_distinct (k : ℕ) : Set (Fin k → ι) := fun j ↦ all_distinct k j
variable {k : ℕ}
abbrev Q (a : Fin k → ι → ℂ) := ∑' j : Fin k → ι,
  indicator (set_all_distinct k) (fun j ↦ ∏ i, a i (j i)) j
abbrev A (hk : 2 ≤ k) (a : Fin k → ι → ℂ) := ENNReal.ofReal <|
  (Finset.univ.image fun i ↦ ‖s (a i)‖).max' ⟨‖s (a ⟨0, zero_lt_of_lt hk⟩)‖, by simp⟩
abbrev B (hk : 2 ≤ k) (a : Fin k → ι → ℂ) := (Finset.univ.image
  fun i ↦ eLpNorm (a i) 2).max' ⟨eLpNorm (a ⟨0, zero_lt_of_lt hk⟩) 2, by simp⟩
end PointwiseEstimate
def C (r : ℕ) : ENNReal := match r with
  | 1 => 1
  | r => 2 ^ ((2: ℝ)⁻¹) * ((2 * r)! - 1) ^ ((2 : ℝ)⁻¹)
end GPRY
end Superorthogonal
end


