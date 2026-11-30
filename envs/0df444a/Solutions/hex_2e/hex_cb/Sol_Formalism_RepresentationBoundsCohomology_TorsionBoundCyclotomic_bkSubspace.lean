-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.bkSubspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:31:49.675659+00:00
-- url     : https://prove2.me/submissions/3865f30a-d04b-420c-91ee-8bed0c5b9df4

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatBKSubspace := by
  intro O F _ _ _ _ _ hO HV HV' _ _ _ _ pair Hf Hf' hann a
  constructor
  · intro h
    rw [hann]
    intro b hb
    by_contra hne
    obtain ⟨t, ht0, htu⟩ := Ring.exists_not_isUnit_of_not_isField hO
    have hinj := IsFractionRing.injective O F
    have ht : algebraMap O F t ≠ 0 := by
      intro h0; exact ht0 (hinj (by rw [h0, map_zero]))
    obtain ⟨o, ho⟩ := h (((algebraMap O F t)⁻¹ / pair a b) • b) (Hf'.smul_mem _ hb)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at ho
    apply htu
    refine IsUnit.of_mul_eq_one o (hinj ?_)
    rw [map_mul, ho, map_one, mul_inv_cancel₀ ht]
  · intro h b hb
    exact ⟨0, by rw [map_zero, (hann a).1 h b hb]⟩
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
