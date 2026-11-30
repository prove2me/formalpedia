-- Prove2me | solution 1 for GlobalTheory.CompleteNakayamaLocal.finite_of_maximalIdeal_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:29.533915+00:00
-- url     : https://prove2.me/submissions/1e3d7bbb-19eb-415f-b3a7-a3cb5cb875e9

import Mathlib
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_62.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOfResidueFiniteComplete
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_75.hex_bb.Thm_GlobalTheory_FormalIsogeny_finite_of_finite_quotient_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompleteNakayamaLocal
namespace GlobalTheory.CompleteNakayamaLocal
theorem _root_.solution : ∀ {B R : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [CommRing R] [IsLocalRing R] (ψ : B →+* R), IsAdicComplete (maximalIdeal B) B → IsAdicComplete (maximalIdeal R) R → (maximalIdeal B).map ψ = maximalIdeal R → ((residue R).comp ψ).Finite → ψ.Finite := by
  intro B R _ _ _ _ _ ψ hB hR hmap hres
  letI : Algebra B R := ψ.toAlgebra
  have hm : (maximalIdeal B).map (algebraMap B R) = maximalIdeal R := hmap
  haveI : IsPrecomplete (maximalIdeal B) B := inferInstance
  haveI : IsHausdorff ((maximalIdeal B).map (algebraMap B R)) R := by
    rw [hm]; infer_instance
  haveI : Module.Finite B (R ⧸ (maximalIdeal B).map (algebraMap B R)) := by
    rw [hm]
    exact hres
  exact GlobalTheory.FormalIsogeny.finite_of_finite_quotient_map (maximalIdeal B)
end GlobalTheory.CompleteNakayamaLocal
