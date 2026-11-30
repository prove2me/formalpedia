-- Prove2me | Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:06:56.140232+00:00
-- url     : https://prove2.me/theorems/68e8fd1a-4c7b-5aaa-9ef9-f297d3f7b97f
-- title:
--   Cup Abs
-- statement:
--   Definitions and structural lemmas for Cup Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/CupAbs.lean

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct CategoryTheory
namespace CrystallineSemistableComparison.CupAbs
universe w₁ w₂ w₃ u₁ u₂ u₃
section BC
variable {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
  {M : Type u₁} {N : Type u₂} {P : Type u₃} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
def bc (f : M →ₗ[R] N →ₗ[R] P) : A ⊗[R] M →ₗ[A] A ⊗[R] N →ₗ[A] A ⊗[R] P :=
  TensorProduct.AlgebraTensorModule.curry
    ((LinearMap.baseChange A (TensorProduct.lift f)).comp
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap)
end BC
section Lim
variable {R : Type} [CommRing R] {S₁ : Sys.{w₁} R} {S₂ : Sys.{w₂} R} {S₃ : Sys.{w₃} R}
def limBil (b : ∀ m, S₁.M m →ₗ[R] S₂.M m →ₗ[R] S₃.M m)
    (hb : ∀ m x y, S₃.r m (b (m + 1) x y) = b m (S₁.r m x) (S₂.r m y)) : S₁.lim →ₗ[R] S₂.lim →ₗ[R] S₃.lim :=
  LinearMap.mk₂ R (fun x y => ⟨fun m => b m (x.1 m) (y.1 m), fun m => by rw [hb, x.2 m, y.2 m]⟩)
    (fun x x' y => Subtype.ext (funext fun m => by simp))
    (fun c x y => Subtype.ext (funext fun m => by simp))
    (fun x y y' => Subtype.ext (funext fun m => by simp))
    (fun c x y => Subtype.ext (funext fun m => by simp))
end Lim
section One
end One
end CrystallineSemistableComparison.CupAbs


