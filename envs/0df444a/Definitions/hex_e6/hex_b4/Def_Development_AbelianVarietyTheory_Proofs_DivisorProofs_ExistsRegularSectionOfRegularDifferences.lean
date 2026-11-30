-- Prove2me | Definitions.hex_e6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularSectionOfRegularDifferences
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularSectionOfRegularDifferences
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:24:14.480131+00:00
-- url     : https://prove2.me/theorems/e6b4516f-9ca6-53df-b2aa-53896907557c
-- title:
--   Exists Regular Section Of Regular Differences
-- statement:
--   Definitions and structural lemmas for Exists Regular Section Of Regular Differences, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRegularSectionOfRegularDifferences.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_ab.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCocycleAffineOpenIsCoboundaryStatement
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfValEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer


