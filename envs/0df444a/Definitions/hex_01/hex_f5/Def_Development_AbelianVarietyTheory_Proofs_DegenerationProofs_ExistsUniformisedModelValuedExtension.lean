-- Prove2me | Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModelValuedExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModelValuedExtension
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:21:29.021691+00:00
-- url     : https://prove2.me/theorems/01f5219b-55b8-5152-84d7-2e9276716bef
-- title:
--   Exists Uniformised Model Valued Extension
-- statement:
--   Definitions and structural lemmas for Exists Uniformised Model Valued Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUniformisedModelValuedExtension.lean

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_23.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullZetaEq
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_0a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPointStatement
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
namespace GlobalTheory.Ex.ExtModel
end GlobalTheory.Ex.ExtModel


