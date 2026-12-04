-- Prove2me | Definitions.hex_bd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalization
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:45:23.093344+00:00
-- url     : https://prove2.me/theorems/bdb586a3-3db2-5d33-b58b-279f9b93dcd0
-- title:
--   Is Localization
-- statement:
--   Definitions and structural lemmas for Is Localization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalization.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DiagLoc
variable {K κ' : Type} [Field K] [Field κ'] [Algebra ℂ K] [Algebra ℂ κ']
def ker (σ : K →ₐ[ℂ] κ') : Ideal (K ⊗[ℂ] κ') :=
  RingHom.ker (Algebra.TensorProduct.productMap σ (AlgHom.id ℂ κ'))
instance ker_isPrime (σ : K →ₐ[ℂ] κ') : (ker σ).IsPrime := RingHom.ker_isPrime _
theorem primeCompl_le (L : Type) [Field L] [Algebra (K ⊗[ℂ] κ') L] [IsFractionRing (K ⊗[ℂ] κ') L]
    (σ : K →ₐ[ℂ] κ') :
    (ker σ).primeCompl ≤ nonZeroDivisors (K ⊗[ℂ] κ') := by
  haveI : IsDomain (K ⊗[ℂ] κ') :=
    Function.Injective.isDomain (algebraMap (K ⊗[ℂ] κ') L) (IsFractionRing.injective _ L)
  intro a ha
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rintro rfl
  exact ha (Ideal.zero_mem _)
variable (L : Type) [Field L] [Algebra (K ⊗[ℂ] κ') L] [IsFractionRing (K ⊗[ℂ] κ') L]
def loc (σ : K →ₐ[ℂ] κ') : Subring L :=
  (Localization.subalgebra.ofField L (ker σ).primeCompl (primeCompl_le L σ)).toSubring
def toLoc (σ : K →ₐ[ℂ] κ') : K ⊗[ℂ] κ' →+* loc L σ :=
  (algebraMap (K ⊗[ℂ] κ') L).codRestrict (loc L σ) fun a =>
    (Localization.subalgebra.ofField L (ker σ).primeCompl (primeCompl_le L σ)).algebraMap_mem a
instance (σ : K →ₐ[ℂ] κ') : Algebra (K ⊗[ℂ] κ') (loc L σ) := (toLoc L σ).toAlgebra
instance isLocalization (σ : K →ₐ[ℂ] κ') : IsLocalization.AtPrime (loc L σ) (ker σ) := by
  have h := Localization.subalgebra.isLocalization_ofField L (ker σ).primeCompl (primeCompl_le L σ)
  let S := Localization.subalgebra.ofField L (ker σ).primeCompl (primeCompl_le L σ)
  let e : S ≃ₐ[K ⊗[ℂ] κ'] loc L σ :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv (ker σ).primeCompl e
instance isLocalRing (σ : K →ₐ[ℂ] κ') : IsLocalRing (loc L σ) :=
  IsLocalization.AtPrime.isLocalRing (loc L σ) (ker σ)
end GlobalTheory.DiagLoc


