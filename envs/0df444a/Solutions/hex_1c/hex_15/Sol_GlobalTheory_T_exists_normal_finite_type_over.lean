-- Prove2me | solution 1 for GlobalTheory.T.exists_normal_finite_type_over
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:10:31.984591+00:00
-- url     : https://prove2.me/submissions/7c83a84b-9bc4-4d0c-a3b0-2b6c2156f363

import Mathlib
import Definitions.hex_14.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOver
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOverStatement
import Theorems.hex_ad.hex_f7.Thm_GlobalTheory_exists_finiteType_isIntegrallyClosed_integral_over
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (A B : Type) [CommRing A] [Algebra.EssFiniteType ℤ A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] (C : Subalgebra A B), Algebra.FiniteType A C → (∀ b : B, ∃ a ∈ C, ∃ s ∈ C, s ≠ 0 ∧ s * b = a) → ∃ C' : Subalgebra A B, C ≤ C' ∧ Algebra.FiniteType A C' ∧ IsIntegrallyClosed C' ∧ ∀ x ∈ C', IsIntegral C x := by
  first | exact @GlobalTheory.exists_finiteType_isIntegrallyClosed_integral_over | exact GlobalTheory.exists_finiteType_isIntegrallyClosed_integral_over | (intros; apply GlobalTheory.exists_finiteType_isIntegrallyClosed_integral_over <;> assumption)
