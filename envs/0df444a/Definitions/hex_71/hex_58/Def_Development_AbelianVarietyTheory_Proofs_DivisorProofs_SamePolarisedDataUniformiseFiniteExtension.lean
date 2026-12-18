-- Prove2me | Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SamePolarisedDataUniformiseFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SamePolarisedDataUniformiseFiniteExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:35:51.995496+00:00
-- url     : https://prove2.me/theorems/715883ea-0ba3-5e46-aae3-b57bddbab18a
-- title:
--   Same Polarised Data Uniformise Finite Extension
-- statement:
--   Definitions and structural lemmas for Same Polarised Data Uniformise Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SamePolarisedDataUniformiseFiniteExtension.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_42.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationCompleteLocalEvenOnTorusStatement
import Definitions.hex_85.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationTransferIsPullDegIdStatement
import Definitions.hex_78.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundlePullbackGrpPullbackStatement
import Definitions.hex_38.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoSectionEvenTranslateSamePolarisedDStatement
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeBundleOfTranslateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


