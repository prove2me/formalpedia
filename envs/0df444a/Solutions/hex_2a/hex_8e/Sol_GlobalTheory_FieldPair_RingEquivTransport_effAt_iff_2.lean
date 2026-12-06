-- Prove2me | solution 2 for GlobalTheory.FieldPair.RingEquivTransport.effAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:12.740297+00:00
-- url     : https://prove2.me/submissions/ca69cb56-a36b-45a8-a31d-311bc18d867c

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_FieldPair_RingEquivTransport_place_place_symm
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_FieldPair_RingEquivTransport_disc_place
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_FieldPair_RingEquivTransport_isPrimeOf_place
import Theorems.hex_7a.hex_31.Thm_GlobalTheory_FieldPair_RingEquivTransport_formMap_ne_zero_iff
import Theorems.hex_a4.hex_bb.Thm_GlobalTheory_FieldPair_RingEquivTransport_mapDomain_apply_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_TopForm_IsFreeGen_formMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
namespace GlobalTheory.FieldPair.RingEquivTransport
theorem _root_.solution {n : ℕ} (R : Subring K) (η : Forms c n) (φ : K →₀ ℚ) :
    EffAt c n R η φ ↔ EffAt c' n (R.map e.toRingHom) (TopForm.formMap n e.toRingHom (RingHom.ext he) η)
      (Finsupp.mapDomain e φ) := by
  unfold EffAt
  rw [formMap_ne_zero_iff e he, mapDomain_apply_zero]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h E' hE' => ?_, fun h E hE => ?_⟩
  · rw [← place_place_symm e he E'] at hE' ⊢
    rw [disc_place]
    exact h _ ((isPrimeOf_place e he _ R).1 hE')
  · rw [← disc_place e he]
    exact h _ ((isPrimeOf_place e he E R).2 hE)
end GlobalTheory.FieldPair.RingEquivTransport
