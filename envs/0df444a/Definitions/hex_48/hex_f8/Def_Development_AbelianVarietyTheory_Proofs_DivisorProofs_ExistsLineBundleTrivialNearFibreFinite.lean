-- Prove2me | Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleTrivialNearFibreFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleTrivialNearFibreFinite
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:05:52.427962+00:00
-- url     : https://prove2.me/theorems/48f87720-b127-595d-bd91-a29016af7ea1
-- title:
--   Exists Line Bundle Trivial Near Fibre Finite
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Trivial Near Fibre Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleTrivialNearFibreFinite.lean

import Mathlib
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LBDescent
end GlobalTheory.LBDescent


