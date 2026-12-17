-- Prove2me | solution 1 for GlobalTheory.T.model_hasDiv_of_genericPoint_projectiveCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:40:22.102493+00:00
-- url     : https://prove2.me/submissions/91179a90-eab4-4314-ac3a-73adfa5e7f55

import Mathlib
import Definitions.hex_30.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHasDivOfGenericPointProjectiveCoords
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_79.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHasDivOfGenericPointProjectiveCoordsStatement
import Theorems.hex_2f.hex_50.Thm_GlobalTheory_UMin_hasDiv_of_pCrd_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k Ω o : Type) [CommRing k] [Field Ω] [Algebra k Ω] [CommRing o] (M : RatModel k Ω) (n : ℕ) (g : M.Z ⟶ PSpace o n) (e : Fin (n + 1) → Ω), PCrd (M.pt ≫ g) e → M.HasDiv e := by
  first | exact @GlobalTheory.UMin.hasDiv_of_pCrd_pt | exact GlobalTheory.UMin.hasDiv_of_pCrd_pt | (intros; apply GlobalTheory.UMin.hasDiv_of_pCrd_pt <;> assumption)
end _root_.GlobalTheory.T
