-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.lemma_three_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:07.104198+00:00
-- url     : https://prove2.me/submissions/8e84fd0c-73a4-4189-96f3-fba902693bed

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : ProductBasisInvariants := by
  intro O A _ _ _ Δ _ _ D₁ D₂ _ _ _ _ _ _ _ _ ρ₁ ρ₂ f N₁ N₂ a hunit hN₁ hf ha hk n hn hinv
  obtain ⟨n₁, hn₁, hfn⟩ := hk n hn
  obtain ⟨r, hr⟩ := hunit.exists_left_inv
  refine ⟨r • ∑ d, ρ₁ d n₁, ?_, ?_, ?_⟩
  · exact N₁.smul_of_tower_mem r (N₁.sum_mem fun d _ => hN₁ d _ hn₁)
  · intro d
    rw [map_smul, map_sum]
    congr 1
    simp only [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft d) _ _ (fun _ => rfl)
  · rw [LinearMap.map_smul_of_tower, map_sum]
    simp only [hf, hfn, ha, hinv]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul O, smul_smul, hr, one_smul]
end Formalism.RepresentationBoundsCohomology.N1
