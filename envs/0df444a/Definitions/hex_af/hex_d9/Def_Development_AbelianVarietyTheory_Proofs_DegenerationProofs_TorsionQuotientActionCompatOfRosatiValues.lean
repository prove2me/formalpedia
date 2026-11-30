-- Prove2me | Definitions.hex_af.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionQuotientActionCompatOfRosatiValues
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionQuotientActionCompatOfRosatiValues
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:07:06.269116+00:00
-- url     : https://prove2.me/theorems/afd911d7-ee9e-5625-861d-648070291c4e
-- title:
--   Torsion Quotient Action Compat Of Rosati Values
-- statement:
--   Definitions and structural lemmas for Torsion Quotient Action Compat Of Rosati Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionQuotientActionCompatOfRosatiValues.lean

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_c3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistIsoTorsionRepresentativeMulEquiv
import Definitions.hex_e6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionActionInValues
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
noncomputable section
namespace GlobalTheory.Relabel
end GlobalTheory.Relabel
end


