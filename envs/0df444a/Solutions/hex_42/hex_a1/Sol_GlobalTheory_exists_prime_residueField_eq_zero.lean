-- Prove2me | solution 1 for GlobalTheory.exists_prime_residueField_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:07:47.229736+00:00
-- url     : https://prove2.me/submissions/68234338-0c23-4995-b9b2-198b06860053

import Mathlib
import Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Theorems.hex_9e.hex_15.Thm_GlobalTheory_exists_prime_natCast_mem_of_finiteType_int
import Theorems.hex_b0.hex_48.Thm_GlobalTheory_finiteType_int_sections
import Theorems.hex_d5.hex_77.Thm_GlobalTheory_mem_primeIdealOf_iff_evaluation_eq_zero
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing TensorProduct
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace GlobalTheory
theorem _root_.solution {Z : Scheme.{0}} (π : Z ⟶ Spec (.of ℤ))
    [LocallyOfFiniteType π] {z : Z} (hz : IsClosed ({z} : Set Z)) :
    ∃ p : ℕ, p.Prime ∧ (p : Z.residueField z) = 0 := by
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial
  haveI := finiteType_int_sections π hV
  haveI := hV.primeIdealOf_isMaximal_of_isClosed ⟨z, hzV⟩ hz
  obtain ⟨p, hp, hpm⟩ :=
    exists_prime_natCast_mem_of_finiteType_int (hV.primeIdealOf ⟨z, hzV⟩).asIdeal
  exact ⟨p, hp, by simpa using (mem_primeIdealOf_iff_evaluation_eq_zero hV hzV _).mp hpm⟩
end GlobalTheory
