-- Prove2me | Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperSmoothConnGroupOfManyTorsionCharP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperSmoothConnGroupOfManyTorsionCharP
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:09:58.293896+00:00
-- url     : https://prove2.me/theorems/57653796-23f7-5c89-9b9a-4ec1bc099890
-- title:
--   Is Proper Smooth Conn Group Of Many Torsion Char P
-- statement:
--   Definitions and structural lemmas for Is Proper Smooth Conn Group Of Many Torsion Char P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperSmoothConnGroupOfManyTorsionCharP.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfSurjective
import Definitions.hex_23.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusAbelianQuotientPDivisibleSmoothGroup
import Definitions.hex_97.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDimLeOfIsClosedImmersionStatement
import Definitions.hex_da.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionTorusExtensionAbelianVarietyLeStatement
import Definitions.hex_87.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfIsQuotOfFinrankEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SerreTateProperness
end GlobalTheory.SerreTateProperness


