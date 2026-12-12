-- Prove2me | Definitions.hex_c6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularFderivConstantVectorUniformised
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularFderivConstantVectorUniformised
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:21:01.911573+00:00
-- url     : https://prove2.me/theorems/c679cef2-5e4d-5e99-8d99-08b6968e5045
-- title:
--   Is Regular Fderiv Constant Vector Uniformised
-- statement:
--   Definitions and structural lemmas for Is Regular Fderiv Constant Vector Uniformised, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularFderivConstantVectorUniformised.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_65.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldAbelianVarietyAlgebraic
import Definitions.hex_91.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertExistsLineBundlePosDefHermitian
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer


