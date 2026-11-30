-- Prove2me | Definitions.hex_5e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepBasisCharpoly
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepBasisCharpoly
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:33:57.563456+00:00
-- url     : https://prove2.me/theorems/5e157e9a-065e-5bc1-9ffa-296213114dc0
-- title:
--   Exists Rep Basis Charpoly
-- statement:
--   Definitions and structural lemmas for Exists Rep Basis Charpoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepBasisCharpoly.lean

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.RepModule
def Rep {R Λ n : Type} [CommRing R] [Ring Λ] [Algebra R Λ] [Fintype n] [DecidableEq n]
    (_ρ : Λ →ₐ[R] Matrix n n R) : Type := n → R
variable {R Λ n : Type} [CommRing R] [Ring Λ] [Algebra R Λ] [Fintype n] [DecidableEq n]
  (ρ : Λ →ₐ[R] Matrix n n R)
instance : AddCommGroup (Rep ρ) := inferInstanceAs (AddCommGroup (n → R))
instance : Module R (Rep ρ) := inferInstanceAs (Module R (n → R))
instance : Module.Free R (Rep ρ) := inferInstanceAs (Module.Free R (n → R))
instance : Module.Finite R (Rep ρ) := inferInstanceAs (Module.Finite R (n → R))
instance : Module Λ (Rep ρ) where
  smul a v := (ρ a *ᵥ (v : n → R) : n → R)
  one_smul v := by
    change ρ 1 *ᵥ _ = _
    rw [map_one]; exact one_mulVec _
  mul_smul a b v := by
    change ρ (a * b) *ᵥ _ = ρ a *ᵥ (ρ b *ᵥ _)
    rw [map_mul]; symm; apply mulVec_mulVec
  smul_zero a := by change ρ a *ᵥ _ = _; apply mulVec_zero
  smul_add a v w := by change ρ a *ᵥ _ = ρ a *ᵥ _ + ρ a *ᵥ _; apply mulVec_add
  add_smul a b v := by
    change ρ (a + b) *ᵥ _ = ρ a *ᵥ _ + ρ b *ᵥ _
    rw [map_add]; apply add_mulVec
  zero_smul v := by
    change ρ 0 *ᵥ _ = _
    rw [map_zero]; apply zero_mulVec
instance : IsScalarTower R Λ (Rep ρ) where
  smul_assoc c a v := by
    change ρ (c • a) *ᵥ _ = c • (ρ a *ᵥ _)
    rw [map_smul]; apply smul_mulVec
def toFun : Rep ρ ≃ₗ[R] (n → R) := LinearEquiv.refl R (n → R)
end GlobalTheory.RepModule


