-- Prove2me | solution 1 for GlobalTheory.T.regAt_local_order_fraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:48:36.697034+00:00
-- url     : https://prove2.me/submissions/70353811-cffa-4591-91cd-6baea45d9d5d

import Mathlib
import Definitions.hex_8f.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFraction
import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_df.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFractionStatement
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_regAt_local_mono_frac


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
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X), (∀ p : Cpt ξ, IsLocalRing (regAt ξ p)) ∧ (∀ p q : Cpt ξ, q.1 ⤳ p.1 → regAt ξ p ≤ regAt ξ q) ∧ (IsCptGen ξ → ∀ (p : Cpt ξ) (a : Ω), ∃ u ∈ regAt ξ p, ∃ v ∈ regAt ξ p, v ≠ 0 ∧ a = u / v) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.regAt_local_mono_frac | exact GlobalTheory.CompanionTheory.Ar.regAt_local_mono_frac | (intros; apply GlobalTheory.CompanionTheory.Ar.regAt_local_mono_frac <;> assumption)
end _root_.GlobalTheory.T
