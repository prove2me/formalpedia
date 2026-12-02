-- Prove2me | solution 1 for GlobalTheory.bijective_prod_quotient_of_mem_annihilator_ker
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:15:07.792547+00:00
-- url     : https://prove2.me/submissions/769965bf-df3e-4a74-b6ca-a5f257e83d71

import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
theorem _root_.solution {ε : A →ₐ[R] R} {e : A}
    (he : e ∈ (RingHom.ker ε).annihilator) (he1 : ε e = 1) :
    Function.Bijective (ε.prod (Ideal.Quotient.mkₐ R (Ideal.span {e})))  := by
  constructor
  · intro a b hab
    have h1 : ε a = ε b := congrArg Prod.fst hab
    have h2 : Ideal.Quotient.mk (Ideal.span {e}) a = Ideal.Quotient.mk (Ideal.span {e}) b := congrArg Prod.snd hab
    have hm : Ideal.Quotient.mk (Ideal.span {e}) (a - b) = 0 := by rw [map_sub, h2, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    have hεc : ε c = 0 := by
      have : ε (a - b) = 0 := by rw [map_sub, h1, sub_self]
      rw [← hc, map_mul, he1, mul_one] at this
      exact this
    have hker : c ∈ RingHom.ker ε := hεc
    have h0 : e * c = 0 := by
      have := Submodule.mem_annihilator.1 he c hker
      simpa using this
    have : a - b = 0 := by rw [← hc, mul_comm, h0]
    exact sub_eq_zero.1 this
  · rintro ⟨r, q⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hme : Ideal.Quotient.mk (Ideal.span {e}) e = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    refine ⟨algebraMap R A r * e + x - e * x, ?_⟩
    ext
    · simp [he1]
    · simp [hme]

