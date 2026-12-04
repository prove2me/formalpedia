-- Prove2me | Definitions.hex_fb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuePulledBackSectionEqImageFieldExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuePulledBackSectionEqImageFieldExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:50:00.226137+00:00
-- url     : https://prove2.me/theorems/fb1bdd1b-a7ac-5d80-b7bf-26f949ec5e5f
-- title:
--   Value Pulled Back Section Eq Image Field Extension
-- statement:
--   Definitions and structural lemmas for Value Pulled Back Section Eq Image Field Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuePulledBackSectionEqImageFieldExtension.lean

import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinCombValueAct
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_b1.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuesNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
namespace GlobalTheory.ValuePullback
end GlobalTheory.ValuePullback


