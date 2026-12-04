-- Prove2me | solution 1 for GlobalTheory.EtaleCompletionLift.finite_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:40:55.964144+00:00
-- url     : https://prove2.me/submissions/7d7e4c8d-4fed-4eb7-9bbd-fc440e957bb3

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift
variable {O S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing S] [IsLocalRing S]
  [IsNoetherianRing S] [Algebra O S]
omit [IsNoetherianRing O]
namespace GlobalTheory.EtaleCompletionLift
theorem _root_.solution (hm : (maximalIdeal O).map (algebraMap O S) = maximalIdeal S)
    [Module.Finite O (S ⧸ maximalIdeal S)] (n : ℕ) :
    Module.Finite O (S ⧸ (maximalIdeal O ^ (n + 1)).map (algebraMap O S)) := by
  rw [Ideal.map_pow, hm]
  have hle : maximalIdeal S ^ (n + 1) ≤ maximalIdeal S := Ideal.pow_le_self n.succ_ne_zero
  refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ O hle)
    (Ideal.Quotient.factor_surjective hle) ?_ (IsNoetherian.noetherian _)
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : x ∈ maximalIdeal S := Ideal.Quotient.eq_zero_iff_mem.1 hx
  exact mem_nilradical.2 ⟨n + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow hx' _⟩
end GlobalTheory.EtaleCompletionLift
