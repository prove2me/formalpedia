-- Prove2me | Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
-- name    : Nikodym_Construction_Scaffold
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:36:30.099047+00:00
-- url     : https://prove2.me/theorems/f1e162cd-86f8-4466-9439-264297867211
-- title:
--   Scaffold
-- statement:
--   Definitions and structural lemmas for Scaffold, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean

import Mathlib
set_option autoImplicit true
namespace Nikodym
structure Scaffold {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
    (b : Module.Basis κ ℤ R) (σ : ι → R →+* ℝ) (φ : R →+* F) (K₀ K₁ : ℝ) : Prop where
  /-- The number of embeddings equals the rank. -/
  card_eq : Fintype.card ι = Fintype.card κ
  /-- Every embedding of every basis vector is bounded by `K₀`. -/
  basis_bound : ∀ i k, |σ i (b k)| ≤ K₀
  /-- Coordinates are controlled by the embeddings. -/
  coord_bound : ∀ (x : R) (T : ℝ), (∀ i, |σ i x| ≤ T) → ∀ k, |(b.repr x k : ℝ)| ≤ K₁ * T
  /-- The trace `∑ i, σ i x` is an integer. -/
  trace_int : ∀ x, ∃ z : ℤ, ∑ i, σ i x = z
  /-- Small elements of the kernel of `φ` vanish. -/
  small_ker : ∀ x, φ x = 0 → ∏ i, |σ i x| < Fintype.card F → x = 0
namespace Scaffold
section Box
variable {R ι : Type*} [CommRing R]
def box (σ : ι → R →+* ℝ) (T : ℝ) : Set R := {x | ∀ i, |σ i x| ≤ T}
def emb (σ : ι → R →+* ℝ) : R →+ EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 fun i ↦ σ i x
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp
variable (σ : ι → R →+* ℝ)
variable {σ}
end Box
section Trace
variable {R ι : Type*} [CommRing R] [Fintype ι]
def trace (σ : ι → R →+* ℝ) (x : R) : ℝ := ∑ i, σ i x
variable (σ : ι → R →+* ℝ)
variable {σ}
end Trace
section WithScaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
theorem box_finite (h : Scaffold b σ φ K₀ K₁) (T : ℝ) : (box σ T).Finite := by
  classical
  set N : ℤ := ⌈K₁ * T⌉ with hN
  have hfin : ((Fintype.piFinset fun _ : κ ↦ Finset.Icc (-N) N : Finset (κ → ℤ)) :
      Set (κ → ℤ)).Finite := Finset.finite_toSet _
  refine (hfin.image fun c ↦ ∑ k, c k • b k).subset ?_
  intro x hx
  refine ⟨fun k ↦ b.repr x k, ?_, b.sum_repr x⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  have hk := h.coord_bound x T hx k
  rw [abs_le] at hk
  have hceil := Int.le_ceil (K₁ * T)
  rw [Finset.mem_Icc]
  constructor
  · have : ((-N : ℤ) : ℝ) ≤ (b.repr x k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((b.repr x k : ℤ) : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
noncomputable def boxFinset (h : Scaffold b σ φ K₀ K₁) (T : ℝ) : Finset R :=
  (h.box_finite T).toFinset
end WithScaffold
end Scaffold
end Nikodym


