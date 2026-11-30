-- Prove2me | solution 1 for GlobalTheory.T.normal_iso_of_integrally_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:13.385695+00:00
-- url     : https://prove2.me/submissions/5c361749-3893-41c6-8e35-bc2379f96a0f

import Mathlib
import Definitions.hex_6b.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalIsoOfIntegrallyClosed
import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_81.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalIsoOfIntegrallyClosedStatement
import Theorems.hex_98.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_NormAt_isoAt_of_integrallyClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (X' : Scheme.{0}) (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (f : X' ⟶ X) (p : Cpt ξ), NormAt ξ' f (RingHom.id Ω) p → (∀ a : Ω, IsIntegral (regAt ξ p) a → a ∈ regAt ξ p) → IsoAt ξ' f (RingHom.id Ω) p := by
  first | exact @GlobalTheory.CompanionTheory.Ar.NormAt.isoAt_of_integrallyClosed | exact GlobalTheory.CompanionTheory.Ar.NormAt.isoAt_of_integrallyClosed | (intros; apply GlobalTheory.CompanionTheory.Ar.NormAt.isoAt_of_integrallyClosed <;> assumption)
end _root_.GlobalTheory.T
