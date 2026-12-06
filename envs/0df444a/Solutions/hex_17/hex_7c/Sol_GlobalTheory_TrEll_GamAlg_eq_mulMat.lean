-- Prove2me | solution 1 for GlobalTheory.TrEll.GamAlg.eq_mulMat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:45.827277+00:00
-- url     : https://prove2.me/submissions/87d9a82a-a759-49eb-bdea-1458acf56e8c

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer
import Theorems.hex_f1.hex_64.Thm_GlobalTheory_TrEll_GamAlg_commute_mulMat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
variable (k : Type) [CommRing k] [Algebra F k]
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {P k J}
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
end
end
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
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.GamAlg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution {φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)} {G : Matrix (Fin n) (Fin n) (k ⊗[F] E)}
    (hG : Commute G (mulMat φ ((1 : k) ⊗ₜ[F] alpha P))) :
    G = mulMat φ (φ.symm (G *ᵥ φ 1)) := by
  have key : ∀ y, G *ᵥ φ y = φ (φ.symm (G *ᵥ φ 1) * y) := fun y => by
    have e1 : φ y = mulMat φ y *ᵥ φ 1 := by rw [mulMat_mulVec, mul_one]
    rw [e1, Matrix.mulVec_mulVec, (commute_mulMat hG y).eq, ← Matrix.mulVec_mulVec, ← φ.apply_symm_apply (G *ᵥ φ 1),
      mulMat_mulVec, LinearEquiv.symm_apply_apply, mul_comm]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  obtain ⟨y, rfl⟩ := φ.surjective v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, key, mulMat_mulVec]
