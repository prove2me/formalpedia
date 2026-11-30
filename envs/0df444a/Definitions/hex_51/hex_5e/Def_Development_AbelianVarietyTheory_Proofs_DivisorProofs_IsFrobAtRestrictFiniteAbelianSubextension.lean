-- Prove2me | Definitions.hex_51.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobAtRestrictFiniteAbelianSubextension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobAtRestrictFiniteAbelianSubextension
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:22:09.55732+00:00
-- url     : https://prove2.me/theorems/515e3b91-656b-54de-87b8-9c9a0d8bc9c5
-- title:
--   Is Frob At Restrict Finite Abelian Subextension
-- statement:
--   Definitions and structural lemmas for Is Frob At Restrict Finite Abelian Subextension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobAtRestrictFiniteAbelianSubextension.lean

import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_85.hex_75.Def_ReciprocityTheory_ClassFieldTheory_GlobalClassField_IsFrobAtMulOfMemInertiaGroup
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
noncomputable section
namespace GlobalTheory.FrobRestrict
variable {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω]
def toOm (e : Ω ≃ₐ[K] AlgebraicClosure K) (L : IntermediateField K (AlgebraicClosure K)) : 𝓞 L →+* Ω :=
  (e.symm.toRingHom.comp L.val.toRingHom).comp (algebraMap (𝓞 L) L)
theorem toOm_mem (e : Ω ≃ₐ[K] AlgebraicClosure K) (L : IntermediateField K (AlgebraicClosure K))
    (A : ValuationSubring Ω) (y : 𝓞 L) : toOm e L y ∈ A :=
  ReciprocityTheory.Gal.mem_of_isIntegral_int A ((Algebra.IsIntegral.isIntegral (R := ℤ) y).map (toOm e L).toIntAlgHom)
def toA (e : Ω ≃ₐ[K] AlgebraicClosure K) (L : IntermediateField K (AlgebraicClosure K))
    (A : ValuationSubring Ω) : 𝓞 L →+* A :=
  (toOm e L).codRestrict A (toOm_mem e L A)
def primeBelow (e : Ω ≃ₐ[K] AlgebraicClosure K) (L : IntermediateField K (AlgebraicClosure K))
    (A : ValuationSubring Ω) : Ideal (𝓞 L) :=
  Ideal.comap (toA e L A) (IsLocalRing.maximalIdeal A)
instance (e : Ω ≃ₐ[K] AlgebraicClosure K) (L : IntermediateField K (AlgebraicClosure K))
    (A : ValuationSubring Ω) : (primeBelow e L A).IsPrime := by
  unfold primeBelow; infer_instance
end GlobalTheory.FrobRestrict


