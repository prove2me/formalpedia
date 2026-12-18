-- Prove2me | solution 1 for GlobalTheory.T.unitaryCharZeroGenericModel_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T08:48:52.790486+00:00
-- url     : https://prove2.me/submissions/f8831cf1-08e1-416d-b93b-4a54aa733e4d

import Mathlib
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharZeroGenericModelNonempty
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_b7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharZeroGenericModelNonemptyStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_6b.hex_21.Thm_GlobalTheory_UPel_HT_Gen_genModel_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Gen
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R' : Type) [CommRing R'] [Algebra ℚ R'] [IsNoetherianRing R'] (gb : GBase D.toG R') (N : ℕ), 3 ≤ N → N.Coprime p → Nonempty (GenModel gb N) := by
  first | (exact @GlobalTheory.UPel.HT.Gen.genModel_nonempty) | (exact GlobalTheory.UPel.HT.Gen.genModel_nonempty) | (intros; apply GlobalTheory.UPel.HT.Gen.genModel_nonempty  <;> assumption)
end _root_.GlobalTheory.T
