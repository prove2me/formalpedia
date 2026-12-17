-- Prove2me | Definitions.hex_4d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupEndomorphismsAdjointPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupEndomorphismsAdjointPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:30:45.374211+00:00
-- url     : https://prove2.me/theorems/4d77545b-e16e-5229-a02d-a3d42294a3bd
-- title:
--   Uniformised Group Endomorphisms Adjoint Pair
-- statement:
--   Definitions and structural lemmas for Uniformised Group Endomorphisms Adjoint Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupEndomorphismsAdjointPair.lean

import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_5d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianEndomorphismUniqueOverDegenerationDatStatement
import Definitions.hex_27.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointEndomorphismUniformisedGroupStatement
import Definitions.hex_1c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointUniformisationEndomorphismLiesOverAdjointStatement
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


