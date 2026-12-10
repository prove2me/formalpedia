-- Prove2me | Definitions.hex_1f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatUnitCocycleLocallyCoboundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatUnitCocycleLocallyCoboundary
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T08:57:26.867576+00:00
-- url     : https://prove2.me/theorems/1f70f0c2-7392-589d-bd6c-50d88459d2bc
-- title:
--   Finite Flat Unit Cocycle Locally Coboundary
-- statement:
--   Definitions and structural lemmas for Finite Flat Unit Cocycle Locally Coboundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFlatUnitCocycleLocallyCoboundary.lean

import Mathlib
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFaithfullyFlatAlgebraOverAffineOpenStatement
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSquareEquivFibreSquareSectionsStatement
import Definitions.hex_13.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleDescendsOnTripleOverlapsStatement
import Definitions.hex_36.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90LocalOfCocycleTensorStatement
import Definitions.hex_4d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitBasicOpenOfCoboundaryIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LBDescent
open TensorProduct
set_option autoImplicit false
namespace GlobalTheory.LBDescent
end GlobalTheory.LBDescent


