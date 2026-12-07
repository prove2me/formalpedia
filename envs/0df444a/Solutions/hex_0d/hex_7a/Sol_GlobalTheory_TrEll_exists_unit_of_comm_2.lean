-- Prove2me | solution 2 for GlobalTheory.TrEll.exists_unit_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:30:35.952938+00:00
-- url     : https://prove2.me/submissions/936a09f2-16b7-42ba-a8e3-a6757097df57

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_0e.hex_b7.Thm_GlobalTheory_TrEll_comm_of_alpha

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
variable {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.TrEll
theorem _root_.solution {φ φ' : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)}
    (G : GL (Fin n) (k ⊗[F] E))
    (hG : (G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) * mulMat φ ((1 : k) ⊗ₜ[F] alpha P) =
      mulMat φ' ((1 : k) ⊗ₜ[F] alpha P) * G) :
    ∃ c : (k ⊗[F] Fld P)ˣ, ∀ y, (G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) *ᵥ φ y = φ' (c * y) := by
  let ψ : (k ⊗[F] Fld P) →ₗ[k ⊗[F] E] (k ⊗[F] Fld P) :=
    φ'.symm.toLinearMap ∘ₗ Matrix.toLin' (G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) ∘ₗ φ.toLinearMap
  let ψ' : (k ⊗[F] Fld P) →ₗ[k ⊗[F] E] (k ⊗[F] Fld P) :=
    φ.symm.toLinearMap ∘ₗ Matrix.toLin' ((G⁻¹ : GL (Fin n) (k ⊗[F] E)) : Matrix (Fin n) (Fin n) (k ⊗[F] E)) ∘ₗ
      φ'.toLinearMap
  have hψ : ∀ y, ψ y = φ'.symm ((G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) *ᵥ φ y) := fun y => rfl
  have hψα : ∀ y, ψ ((1 : k) ⊗ₜ[F] alpha P * y) = (1 : k) ⊗ₜ[F] alpha P * ψ y := by
    intro y
    rw [hψ, hψ, ← mulMat_mulVec, Matrix.mulVec_mulVec, hG, ← Matrix.mulVec_mulVec]
    obtain ⟨w, hw⟩ := φ'.surjective ((G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) *ᵥ φ y)
    rw [← hw, mulMat_mulVec, φ'.symm_apply_apply, φ'.symm_apply_apply]
  have hψψ' : ψ (ψ' 1) = 1 := by
    change φ'.symm ((G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) *ᵥ φ (φ.symm
      (((G⁻¹ : GL (Fin n) (k ⊗[F] E)) : Matrix (Fin n) (Fin n) (k ⊗[F] E)) *ᵥ φ' 1))) = 1
    rw [φ.apply_symm_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, φ'.symm_apply_apply]
  have hmul : ∀ z, ψ z = z * ψ 1 := fun z => by
    rw [← comm_of_alpha ψ hψα z 1, mul_one]
  have hu : ψ' 1 * ψ 1 = 1 := by rw [← hmul, hψψ']
  refine ⟨Units.mkOfMulEqOne (ψ 1) (ψ' 1) (by rw [mul_comm, hu]), fun y => ?_⟩
  rw [Units.val_mkOfMulEqOne, mul_comm, ← hmul, hψ, φ'.apply_symm_apply]
end GlobalTheory.TrEll
