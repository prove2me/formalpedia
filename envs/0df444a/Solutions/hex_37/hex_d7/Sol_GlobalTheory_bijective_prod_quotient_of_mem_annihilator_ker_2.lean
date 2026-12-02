-- Prove2me | solution 2 for GlobalTheory.bijective_prod_quotient_of_mem_annihilator_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:37:00.172737+00:00
-- url     : https://prove2.me/submissions/2d70f5e8-620b-4ca7-ab2d-3b80028e3c27

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_eq_smul_of_mem_annihilator_ker
import Theorems.hex_77.hex_c8.Thm_GlobalTheory_annihilator_ker_eq_span
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
namespace GlobalTheory
theorem _root_.solution {ε : A →ₐ[R] R} {e : A}
    (he : e ∈ (RingHom.ker ε).annihilator) (he1 : ε e = 1) :
    Function.Bijective (ε.prod (Ideal.Quotient.mkₐ R (Ideal.span {e}))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun ⟨r, q⟩ => ?_⟩
  · have h1 : ε a = 0 := congrArg Prod.fst ha
    have h2 : a ∈ Ideal.span {e} := Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.snd ha)
    rw [← annihilator_ker_eq_span he he1] at h2
    rw [eq_smul_of_mem_annihilator_ker he he1 h2, h1, zero_smul]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h0 : Ideal.Quotient.mkₐ R (Ideal.span {e}) e = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e)
    refine ⟨a + (r - ε a) • e, Prod.ext ?_ ?_⟩
    · simp [he1]
    · change Ideal.Quotient.mkₐ R (Ideal.span {e}) (a + (r - ε a) • e) = _
      rw [map_add, map_smul, h0, smul_zero, add_zero]; rfl
end GlobalTheory
