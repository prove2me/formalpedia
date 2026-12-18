-- Prove2me | Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordFormalEndomorphismAlgebraic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordFormalEndomorphismAlgebraic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T03:21:43.912686+00:00
-- url     : https://prove2.me/theorems/ab9920d9-6cf7-5acd-b39e-851ea6c24ab1
-- title:
--   Mumford Formal Endomorphism Algebraic
-- statement:
--   Definitions and structural lemmas for Mumford Formal Endomorphism Algebraic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordFormalEndomorphismAlgebraic.lean

import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_6d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianGenericFibreHomExtendsNormalNoetheriaStatement
import Definitions.hex_ce.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordThickeningEndomorphismMapsSectionsStatement
import Definitions.hex_e4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFibreHomOfFormalSectionRatiosStatement
import Definitions.hex_27.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningEqOfGenericSectionRatiosStatement
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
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


