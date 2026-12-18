-- Prove2me | solution 1 for GlobalTheory.T.harrisTaylorIntegralModel_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T07:38:49.093608+00:00
-- url     : https://prove2.me/submissions/13ffc68c-92d0-4569-8bf0-dc774f7533ae

import Mathlib
import Definitions.hex_f7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonempty
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0b.hex_14.Thm_GlobalTheory_UPel_HT_model_nonempty
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → Nonempty (Model b N) := by
  first | (exact @GlobalTheory.UPel.HT.model_nonempty) | (exact GlobalTheory.UPel.HT.model_nonempty) | (intros; apply GlobalTheory.UPel.HT.model_nonempty  <;> assumption)
end _root_.GlobalTheory.T
