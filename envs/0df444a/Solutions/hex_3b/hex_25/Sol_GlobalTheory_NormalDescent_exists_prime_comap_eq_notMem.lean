-- Prove2me | solution 1 for GlobalTheory.NormalDescent.exists_prime_comap_eq_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:41:25.470648+00:00
-- url     : https://prove2.me/submissions/a7188a49-0b41-49fb-b730-ecbac082bb5c

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
import Definitions.hex_4f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemBasicOpenOfMemBasicOpenNormCoeff
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_NormalDescent_mem_of_forall_mem_prime
import Theorems.hex_9a.hex_75.Thm_GlobalTheory_NormalDescent_algebraMap_normCoeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalDescent
open Polynomial TensorProduct
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
namespace GlobalTheory.NormalDescent
theorem _root_.solution (φ : A →+* B) (hφ : φ.Finite) (b : B) (p : Ideal A) [p.IsPrime] (k : ℕ)
    (hk : 1 ≤ k) (h : normCoeff φ hφ b k ∉ p) : ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap φ = p ∧ b ∉ Q := by
  by_contra hne
  push Not at hne
  apply h
  by_cases hex : ∃ a : A, algebraMap A (FractionRing A) a = (charK φ hφ (FractionRing A) b).reverse.coeff k
  · exact mem_of_forall_mem_prime φ hφ b p hne k hk _ (algebraMap_normCoeff φ hφ b k hex)
  · rw [normCoeff, dif_neg hex]
    exact p.zero_mem
end GlobalTheory.NormalDescent
