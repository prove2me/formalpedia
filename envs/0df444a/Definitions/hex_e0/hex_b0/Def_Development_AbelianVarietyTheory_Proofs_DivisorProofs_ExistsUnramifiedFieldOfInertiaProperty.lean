-- Prove2me | Definitions.hex_e0.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedFieldOfInertiaProperty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedFieldOfInertiaProperty
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:54:21.961671+00:00
-- url     : https://prove2.me/theorems/e0b0af1e-ff6e-52a0-a6f3-aacc1382db1a
-- title:
--   Exists Unramified Field Of Inertia Property
-- statement:
--   Definitions and structural lemmas for Exists Unramified Field Of Inertia Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnramifiedFieldOfInertiaProperty.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositumIntermediateFieldExistsPlaceValuationE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
namespace GlobalTheory.InertiaGood
end GlobalTheory.InertiaGood


