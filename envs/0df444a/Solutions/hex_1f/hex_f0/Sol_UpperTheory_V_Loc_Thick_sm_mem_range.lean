-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.sm_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:34:19.951583+00:00
-- url     : https://prove2.me/submissions/ef328e70-df35-44a6-a749-b10d437e2533

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable {A V : Type} [CommRing A] [Algebra Q A] [AddCommGroup V] [Module A V] [Module Q V] [IsScalarTower Q A V]
  {F P : Type} [Field F] [Algebra Q F] [CommRing P] [Algebra Q P] [Algebra F P] [IsScalarTower Q F P]
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution (Φ : Submodule Q P) (hΦ : ∀ (k : F), ∀ b ∈ Φ, k • b ∈ Φ) (c : A ⊗[Q] F) {y : V ⊗[Q] P}
    (hy : y ∈ LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V →ₗ[A] V) Φ.subtype)) :
    sm V P c y ∈ LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V →ₗ[A] V) Φ.subtype) := by
  obtain ⟨y, rfl⟩ := hy
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  | tmul a k =>
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | tmul v b => exact ⟨(a • v) ⊗ₜ ⟨k • b.1, hΦ k _ b.2⟩, by simp [sm_tmul]⟩
end UpperTheory.V.Loc.Thick
