-- Prove2me | Definitions.hex_bb.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSpecializesSemiAbelianSquareSameProjections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSpecializesSemiAbelianSquareSameProjections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:32:13.452936+00:00
-- url     : https://prove2.me/theorems/bbb11869-75fd-580c-bfc3-965c06cead7b
-- title:
--   Eq Of Specializes Semi Abelian Square Same Projections
-- statement:
--   Definitions and structural lemmas for Eq Of Specializes Semi Abelian Square Same Projections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfSpecializesSemiAbelianSquareSameProjections.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFromSpecResidueFieldCompOfIsClosedOfClosStatement
import Definitions.hex_00.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFibreAndEqOfSpecializesOfIsFinite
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
end GlobalTheory.Mum


