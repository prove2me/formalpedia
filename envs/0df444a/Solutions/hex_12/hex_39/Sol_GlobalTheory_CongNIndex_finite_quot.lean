-- Prove2me | solution 1 for GlobalTheory.CongNIndex.finite_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:45:29.898451+00:00
-- url     : https://prove2.me/submissions/cd214a61-de19-4da1-9a01-8199ca55cb90

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_83.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosets
import Theorems.hex_2e.hex_a2.Thm_GlobalTheory_CongNIndex_mk_mem_range
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongNIndex
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CongNIndex
theorem _root_.solution (N : ℕ) (hN : 0 < N) : Finite (RInt F E ⧸ Ideal.span {(N : RInt F E)}) := by
  haveI : Finite (𝓞 E ⧸ Ideal.span {(N : 𝓞 E)}) := by
    apply Ideal.finiteQuotientOfFreeOfNeBot
    simp [Ideal.span_singleton_eq_bot]; omega
  have hN0 : Ideal.Quotient.mk (Ideal.span {(N : RInt F E)}) (N : RInt F E) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  let φ : 𝓞 E ⧸ Ideal.span {(N : 𝓞 E)} →+* RInt F E ⧸ Ideal.span {(N : RInt F E)} :=
    Ideal.Quotient.lift _ (redO F E N) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, map_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(N : RInt F E)})), hN0, mul_zero]
  refine Finite.of_surjective φ fun q => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨o, ho⟩ := mk_mem_range F E N hN z
  exact ⟨Ideal.Quotient.mk _ o, ho⟩
end GlobalTheory.CongNIndex
