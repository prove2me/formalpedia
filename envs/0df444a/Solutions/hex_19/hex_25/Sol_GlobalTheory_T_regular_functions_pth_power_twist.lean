-- Prove2me | solution 1 for GlobalTheory.T.regular_functions_pth_power_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:48:42.239937+00:00
-- url     : https://prove2.me/submissions/f83d82a7-4b27-43ec-9d1b-e6831b109485

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_70.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFunctionsPthPowerTwist
import Definitions.hex_dd.hex_e1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_RegularFunctionsPthPowerTwist
import Theorems.hex_1e.hex_e2.Thm_GlobalTheory_DI_pow_mul_locRing_subset_regularAt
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
theorem _root_.solution : ∀ {X : Scheme.{0}} [IsIntegral X] (p : ℕ) (G H : CartierDiv X) (y : X), (H - p • G).Eff → {z : X.functionField | ∃ c ∈ {c : X.functionField | G.RegularAt y c}, ∃ b ∈ locRing y, z = c ^ p * b} ⊆ {c | H.RegularAt y c} := by
  first | exact @_root_.GlobalTheory.DI.pow_mul_locRing_subset_regularAt | exact _root_.GlobalTheory.DI.pow_mul_locRing_subset_regularAt | (intros; apply _root_.GlobalTheory.DI.pow_mul_locRing_subset_regularAt <;> assumption)
end _root_.GlobalTheory.T
