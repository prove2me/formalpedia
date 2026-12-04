-- Prove2me | solution 1 for GlobalTheory.T.local_ring_image_stalk_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:04:40.272627+00:00
-- url     : https://prove2.me/submissions/adcd95bb-6a09-497a-9ee5-fb5b388289aa

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_5c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingImageStalkMap
import Definitions.hex_cf.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LocalRingImageStalkMap
import Theorems.hex_e7.hex_f7.Thm_GlobalTheory_DI_mem_locRing_iff_exists_stalkIm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.LogPair GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X Y : Scheme.{0}} [IsIntegral X] (π : X ⟶ Y) (y : X) (h : π (genericPoint X) ⤳ π y), Function.Surjective (π.stalkMap y).hom → ∀ c : X.functionField, c ∈ locRing y ↔ ∃ z ∈ stalkIm h, (π.stalkMap (genericPoint X)).hom z = c := by
  first | exact @_root_.GlobalTheory.DI.mem_locRing_iff_exists_stalkIm | exact _root_.GlobalTheory.DI.mem_locRing_iff_exists_stalkIm | (intros; apply _root_.GlobalTheory.DI.mem_locRing_iff_exists_stalkIm <;> assumption)
end _root_.GlobalTheory.T
