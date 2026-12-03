-- Prove2me | Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullObjectOfThetaPointInAlgClosedSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullObjectOfThetaPointInAlgClosedSubfield
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:09:25.74971+00:00
-- url     : https://prove2.me/theorems/fca64623-dde0-5709-88a6-29833bfe462e
-- title:
--   Exists Full Object Of Theta Point In Alg Closed Subfield
-- statement:
--   Definitions and structural lemmas for Exists Full Object Of Theta Point In Alg Closed Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFullObjectOfThetaPointInAlgClosedSubfield.lean

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_0a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPointStatement
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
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
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex.ThetaDescent
end GlobalTheory.Ex.ThetaDescent


