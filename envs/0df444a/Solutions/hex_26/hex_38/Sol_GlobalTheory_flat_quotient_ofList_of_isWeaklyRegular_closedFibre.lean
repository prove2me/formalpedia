-- Prove2me | solution 1 for GlobalTheory.flat_quotient_ofList_of_isWeaklyRegular_closedFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T23:29:46.847802+00:00
-- url     : https://prove2.me/submissions/7a3a643f-ea0d-4409-9535-45da5b95c717

import Mathlib
import Definitions.hex_c7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatCokerOfInjectiveModMaximalIdeal
import Definitions.hex_04.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FlatQuotientWeaklyRegular
import Theorems.hex_fa.hex_39.Thm_GlobalTheory_flat_quotient_sup_span_singleton
import Theorems.hex_3e.hex_55.Thm_GlobalTheory_mem_sup_of_isSMulRegular_quotient_quotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (V A : Type) [CommRing V] [IsNoetherianRing V] [IsLocalRing V] [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [Algebra V A] [IsLocalHom (algebraMap V A)] [Module.Flat V A] (rs : List A), (∀ r ∈ rs, r ∈ maximalIdeal A) → RingTheory.Sequence.IsWeaklyRegular (A ⧸ (maximalIdeal V).map (algebraMap V A)) rs → Module.Flat V (A ⧸ Ideal.ofList rs) := by
  intro V A _ _ _ _ _ _ _ _ _ rs _ hreg
  have key : ∀ i, i ≤ rs.length → Module.Flat V (A ⧸ Ideal.ofList (rs.take i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [List.take_zero, Ideal.ofList_nil]
      exact Module.Flat.of_linearEquiv
        ((Submodule.quotEquivOfEqBot (⊥ : Ideal A) rfl).restrictScalars V)
    | succ i ih =>
      intro hi
      have hi' : i < rs.length := hi
      haveI := ih hi'.le
      rw [List.take_succ_eq_append_getElem hi', Ideal.ofList_append, Ideal.ofList_singleton]
      exact flat_quotient_sup_span_singleton V A _ _
        (mem_sup_of_isSMulRegular_quotient_quotient _ _ _ (hreg.regular_mod_prev i hi'))
  have h := key rs.length le_rfl
  rwa [List.take_length] at h
end GlobalTheory
