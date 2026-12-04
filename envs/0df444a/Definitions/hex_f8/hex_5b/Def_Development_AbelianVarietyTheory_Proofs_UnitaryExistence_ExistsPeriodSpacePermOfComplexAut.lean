-- Prove2me | Definitions.hex_f8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodSpacePermOfComplexAut
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodSpacePermOfComplexAut
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:43:48.843416+00:00
-- url     : https://prove2.me/theorems/f85b54c3-70cb-533d-b2f4-201979a94fee
-- title:
--   Exists Period Space Perm Of Complex Aut
-- statement:
--   Definitions and structural lemmas for Exists Period Space Perm Of Complex Aut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPeriodSpacePermOfComplexAut.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_96.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPermPeriodSpacesComplexAut
import Definitions.hex_ab.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RegularFunctionConstOfFiniteValuesAnyLevelStatement
import Definitions.hex_a3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffFieldIdempotentsPeriodSpacesAnyLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
namespace GlobalTheory.ConjPermutesAnyLevel
open GlobalTheory.ConjPermutes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
end GlobalTheory.ConjPermutesAnyLevel


