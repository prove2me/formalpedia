-- Prove2me | Definitions.hex_ae.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:53.863303+00:00
-- url     : https://prove2.me/theorems/aed22a66-1a50-56bf-a385-5f08bc4616ca
-- title:
--   Base Lin
-- statement:
--   Definitions and structural lemmas for Base Lin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLin.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N
open Matrix
def splitRT (Kf : Type) [Field Kf] (r t : ℕ) : (Fin (r + t) → Kf) ≃ₗ[Kf] ((Fin r → Kf) × (Fin t → Kf)) :=
  (LinearEquiv.funCongrLeft Kf Kf finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin t) Kf Kf)
section Block
variable {Γ k : Type} [Group Γ] [Field k] {a b : ℕ}
def blockHom (k : Type) [Field k] (a b : ℕ) :
    Matrix (Fin a) (Fin a) k × Matrix (Fin b) (Fin b) k →* Matrix (Fin (a + b)) (Fin (a + b)) k :=
  ((LinearMap.toMatrixAlgEquiv' : Module.End k (Fin (a + b) → k) ≃ₐ[k] _).toAlgHom.toRingHom.toMonoidHom).comp
    (((splitRT k a b).symm.conjRingEquiv.toRingHom.toMonoidHom).comp
      (((LinearMap.prodMapAlgHom k (Fin a → k) (Fin b → k)).toRingHom.toMonoidHom).comp
        (MonoidHom.prodMap (Matrix.toLinAlgEquiv' : Matrix (Fin a) (Fin a) k ≃ₐ[k] _).toAlgHom.toRingHom.toMonoidHom
          (Matrix.toLinAlgEquiv' : Matrix (Fin b) (Fin b) k ≃ₐ[k] _).toAlgHom.toRingHom.toMonoidHom)))
def blockRep (ρ : Γ →* GL (Fin a) k) (ρ' : Γ →* GL (Fin b) k) : Γ →* GL (Fin (a + b)) k :=
  (Units.map (blockHom k a b)).comp
    ((MulEquiv.prodUnits.symm : _ ≃* (Matrix (Fin a) (Fin a) k × Matrix (Fin b) (Fin b) k)ˣ).toMonoidHom.comp
      (ρ.prod ρ'))
def diagGL (χ : Fin b → Γ →* kˣ) : Γ →* GL (Fin b) k where
  toFun g := ⟨Matrix.diagonal fun c => ((χ c g : kˣ) : k), Matrix.diagonal fun c => (((χ c g)⁻¹ : kˣ) : k),
    by rw [Matrix.diagonal_mul_diagonal]; simp, by rw [Matrix.diagonal_mul_diagonal]; simp⟩
  map_one' := by
    apply Units.ext
    simp
  map_mul' g h := by
    apply Units.ext
    simp [Matrix.diagonal_mul_diagonal]
end Block
end Formalism.MainNotions.N


