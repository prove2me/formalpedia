-- Prove2me | solution 1 for GlobalTheory.T.map_comap_eq_comap_map_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T21:30:02.645873+00:00
-- url     : https://prove2.me/submissions/2e7cda67-7bc2-4aa7-8f91-95b65e8f2d95

import Mathlib
import Definitions.hex_98.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComapFlat
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_ae.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComapFlatStatement
import Theorems.hex_81.hex_7f.Thm_GlobalTheory_FlatBaseChangeIdeal_map_comap_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw GlobalTheory.FormalAlg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (W W' V V' : Scheme.{0}) (π : W' ⟶ W) (g : V ⟶ W) (g' : V' ⟶ W') (π' : V' ⟶ V), IsPullback g' π' π g → Flat g → QuasiCompact π → ∀ T : W'.IdealSheafData, (T.map π).comap g = (T.comap g').map π' := by
  first | exact @GlobalTheory.FlatBaseChangeIdeal.map_comap_flat | exact GlobalTheory.FlatBaseChangeIdeal.map_comap_flat | (intros; apply GlobalTheory.FlatBaseChangeIdeal.map_comap_flat <;> assumption)
end _root_.GlobalTheory.T
