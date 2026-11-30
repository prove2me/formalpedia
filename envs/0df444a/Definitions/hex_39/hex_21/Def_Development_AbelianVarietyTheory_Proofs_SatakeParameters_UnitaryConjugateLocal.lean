-- Prove2me | Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:19.868182+00:00
-- url     : https://prove2.me/theorems/39217803-540a-44a7-b821-de58d4077334
-- title:
--   Unitary Conjugate Local
-- statement:
--   Definitions and structural lemmas for Unitary Conjugate Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UStab
open GlobalTheory.HermCSA
open scoped TensorProduct
section Ring
variable {R : Type} [Ring R]
def IsUn (σ : R →+ R) (g : R) : Prop := σ g * g = 1
def SConj (γ δ : R) : Prop := ∃ x : Rˣ, δ = x * γ * ↑x⁻¹
def UConj (σ : R →+ R) (δ δ' : R) : Prop := ∃ g : Rˣ, σ g * g = 1 ∧ δ' = g * δ * ↑g⁻¹
end Ring
def IsRegElt (F : Type) {C : Type} [Field F] [Ring C] [Algebra F C] (γ : C) : Prop :=
  Module.finrank F (Algebra.adjoin F {γ}) ^ 2 = Module.finrank F C
abbrev sK {C : Type} [Ring C] (s : C →+ C) (K : Type) [CommRing K] : K ⊗[ℤ] C →+ K ⊗[ℤ] C :=
  (ext C K s).toAddMonoidHom
section Ext
variable {C : Type} [Ring C] (s : C →+ C) (K : Type) [CommRing K]
@[simp] theorem sK_tmul (k : K) (c : C) : sK s K (k ⊗ₜ c) = k ⊗ₜ s c := rfl
theorem sK_mul (hm : ∀ x y, s (x * y) = s y * s x) (u v : K ⊗[ℤ] C) :
    sK s K (u * v) = sK s K v * sK s K u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul k c =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul k' c' => simp [Algebra.TensorProduct.tmul_mul_tmul, hm, mul_comm]
    | add v w hv hw => rw [mul_add, map_add, map_add, hv, hw, add_mul]
  | add u w hu hw => rw [add_mul, map_add, map_add, hu, hw, mul_add]
theorem sK_sK (hi : ∀ x, s (s x) = x) (u : K ⊗[ℤ] C) : sK s K (sK s K u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul k c => simp [hi]
  | add u w hu hw => rw [map_add, map_add, hu, hw]
end Ext
section Grp
variable {G : Type} [Group G]
end Grp
section Alg
variable {R : Type} [Ring R] (σ : R →+ R)
theorem σ_one (hm : ∀ x y, σ (x * y) = σ y * σ x) (hi : ∀ x, σ (σ x) = x) : σ 1 = 1 := by
  have h := hm (σ 1) 1
  rw [mul_one, hi] at h
  simpa using h.symm
def σU (hm : ∀ x y, σ (x * y) = σ y * σ x) (hi : ∀ x, σ (σ x) = x) (u : Rˣ) : Rˣ :=
  ⟨σ u, σ ↑u⁻¹, by rw [← hm, Units.inv_mul, σ_one σ hm hi], by rw [← hm, Units.mul_inv, σ_one σ hm hi]⟩
end Alg
section Alg2
variable {R : Type} [Ring R] (σ : R →+ R) (hm : ∀ x y, σ (x * y) = σ y * σ x) (hi : ∀ x, σ (σ x) = x)
include hm hi
end Alg2
end GlobalTheory.UStab
namespace GlobalTheory.UStab
open GlobalTheory.HermCSA NumberField
open scoped TensorProduct
section Loc
variable {C : Type} [Ring C] (s : C →+ C) (hm : ∀ x y, s (x * y) = s y * s x) (hi : ∀ x, s (s x) = x)
  (K : Type) [CommRing K]
def uK (x : Cˣ) : (K ⊗[ℤ] C)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : C →ₐ[ℤ] K ⊗[ℤ] C).toMonoidHom x
include hm hi
end Loc
end GlobalTheory.UStab
namespace GlobalTheory.UStab
open GlobalTheory.HermCSA NumberField
open scoped TensorProduct
section Loc2
variable {C : Type} [Ring C] (s : C →+ C) (hm : ∀ x y, s (x * y) = s y * s x) (hi : ∀ x, s (s x) = x)
  (K : Type) [CommRing K]
include hm hi
end Loc2
end GlobalTheory.UStab


