-- Prove2me | Definitions.hex_80.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSectionNormMultiple
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSectionNormMultiple
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:53:52.760849+00:00
-- url     : https://prove2.me/theorems/8062ed45-ca5f-5832-8d97-b5d20e66cb0b
-- title:
--   Exists Section Norm Multiple
-- statement:
--   Definitions and structural lemmas for Exists Section Norm Multiple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSectionNormMultiple.lean

import Mathlib
import Definitions.hex_be.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinOrderIff
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeneratorsCompare
namespace GlobalTheory.RigPullExists
end GlobalTheory.RigPullExists


