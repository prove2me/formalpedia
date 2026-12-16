-- Prove2me | Definitions.hex_c3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionSplitClosedFibreRationalTwo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionSplitClosedFibreRationalTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:11:21.03615+00:00
-- url     : https://prove2.me/theorems/c34d59bc-504c-5815-8ab5-136bd07d3e7a
-- title:
--   Exists Finite Extension Split Closed Fibre Rational Two
-- statement:
--   Definitions and structural lemmas for Exists Finite Extension Split Closed Fibre Rational Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtensionSplitClosedFibreRationalTwo.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ec.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitClosed
import Definitions.hex_f0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinExtTqClosedFibre
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_e9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompleteDVRCharZeroOfFiniteInjectiveExtensionStatement
import Definitions.hex_c4.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtTwoTorsionRationalPullbacksStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
noncomputable section
end
end GlobalTheory.Mum


