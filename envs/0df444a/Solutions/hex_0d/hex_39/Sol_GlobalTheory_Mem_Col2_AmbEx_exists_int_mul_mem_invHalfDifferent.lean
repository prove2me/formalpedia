-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AmbEx.exists_int_mul_mem_invHalfDifferent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:50:59.452902+00:00
-- url     : https://prove2.me/submissions/96063341-13d4-4c77-9279-c4f7d8ef923d

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_a6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKGStatement
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexLinearExtensionOfTraceIsometryStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMemStatement
import Definitions.hex_b3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrimeStatement
import Definitions.hex_6b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualLatticeStandardAtRationalPrimeStatement
import Definitions.hex_0f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeOverSplitNotMemConjStatement
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapSingleSpanAlgebraMapNumberFieldStatement
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionCapitulationComplexStatement
import Definitions.hex_c5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLatticeStatement
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Theorems.hex_d1.hex_93.Thm_Formalism_BasicNotions_factMMUnimodular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Matrix
open scoped BigOperators
open GlobalTheory.Mem.Col2.AmbEx
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.Col2.AmbEx
theorem _root_.solution (x : H.E) : ∃ N : ℤ, N ≠ 0 ∧ (N : H.E) * x ∈ H.AA0 := by
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ H.AA0, a ≠ 0 := by
    by_contra h
    push Not at h
    refine one_ne_zero (h 1 ((factMMUnimodular R H 1).2 fun y hy => ?_))
    rw [h y hy, map_zero, mul_zero, map_zero]
    exact zero_mem _
  obtain ⟨N, hN, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ H.E).2
    (Algebra.IsAlgebraic.isAlgebraic (x / a))).exists_integral_multiple
  refine ⟨N, hN, ?_⟩
  have h := (H.AA0 : Submodule (𝓞 H.E) H.E).smul_mem (⟨N • (x / a), hi⟩ : 𝓞 H.E) ha
  have e : (⟨N • (x / a), hi⟩ : 𝓞 H.E) • a = (N : H.E) * x := by
    change (N • (x / a)) * a = _
    rw [zsmul_eq_mul]
    field_simp
  rw [← e]
  exact h
end GlobalTheory.Mem.Col2.AmbEx
