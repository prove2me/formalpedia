-- Prove2me | Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:16:56.124222+00:00
-- url     : https://prove2.me/theorems/7e5c3129-32cd-4aff-8206-0135864007a1
-- title:
--   Type Deform Alg
-- statement:
--   Definitions and structural lemmas for Type Deform Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
structure Red {X X' : Type} [AddCommGroup X] [Module B X] [Module Q X] [AddCommGroup X'] [Module E X'] [Module Q X']
    (p : X →ₗ[Q] X') (Λ : (B →ₗ[E] E) → X →ₗ[Q] X') : Prop where
  surj : Function.Surjective p
  smul : ∀ a x, p (a • x) = π a • p x
  ker : ∀ x, p x = 0 → x ∈ (RingHom.ker π • ⊤ : Submodule B X)
  form : ∀ (f : B →ₗ[E] E) j, (∀ a, f (a * j) = π a * f j) → ∀ x, Λ f (j • x) = f j • p x
variable {π}
section
variable {X X' : Type} [AddCommGroup X] [Module B X] [Module Q X] [AddCommGroup X'] [Module E X'] [Module Q X']
  {p : X →ₗ[Q] X'} {Λ : (B →ₗ[E] E) → X →ₗ[Q] X'}
variable [IsScalarTower Q B X] [IsScalarTower Q E X']
end
section Sm
variable {A V : Type} [CommRing A] [Algebra Q A] [AddCommGroup V] [Module A V] [Module Q V] [IsScalarTower Q A V]
  {F P : Type} [Field F] [Algebra Q F] [CommRing P] [Algebra Q P] [Algebra F P] [IsScalarTower Q F P]
variable (V P) in

noncomputable def sm : A ⊗[Q] F →ₗ[Q] Module.End Q (V ⊗[Q] P) :=
  (TensorProduct.homTensorHomMap (RingHom.id Q) V P V P).comp
    (TensorProduct.map (Algebra.lsmul Q Q V : A →ₐ[Q] Module.End Q V).toLinearMap
      (Algebra.lsmul Q Q P : F →ₐ[Q] Module.End Q P).toLinearMap)
theorem sm_tmul (a : A) (k : F) (v : V) (b : P) : sm V P (a ⊗ₜ[Q] k) (v ⊗ₜ[Q] b) = (a • v) ⊗ₜ[Q] (k • b) := by
  simp [sm]
theorem sm_mul (c d : A ⊗[Q] F) (y : V ⊗[Q] P) : sm V P (c * d) y = sm V P c (sm V P d y) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]
  | tmul a k =>
  induction d using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy]
  | tmul a' k' =>
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v b => simp only [Algebra.TensorProduct.tmul_mul_tmul, sm_tmul, mul_smul]
theorem sm_left (a : A) (y : V ⊗[Q] P) : sm V P (a ⊗ₜ[Q] (1 : F)) y = a • y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul v b => simp only [sm_tmul, one_smul, smul_tmul']
theorem sm_smul (a : A) (c : A ⊗[Q] F) (y : V ⊗[Q] P) : sm V P (a • c) y = a • sm V P c y := by
  rw [Algebra.smul_def, sm_mul, Algebra.TensorProduct.algebraMap_apply, sm_left]
  rfl
noncomputable def par (F : Type) [Field F] [Algebra Q F] [Algebra F P] [IsScalarTower Q F P] {ι : Type} [Fintype ι]
    (x : ι → V ⊗[Q] P) : (ι → A ⊗[Q] F) →ₗ[A] V ⊗[Q] P where
  toFun c := ∑ a, sm V P (c a) (x a)
  map_add' c d := by simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, sm_smul, Finset.smul_sum, RingHom.id_apply]
variable {A' V' : Type} [CommRing A'] [Algebra Q A'] [AddCommGroup V'] [Module A' V'] [Module Q V']
  [IsScalarTower Q A' V']
end Sm
end UpperTheory.V.Loc.Thick


