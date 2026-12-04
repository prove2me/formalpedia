-- Prove2me | Definitions.hex_61.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeBaseChangeFieldAndComm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeBaseChangeFieldAndComm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:39:41.515485+00:00
-- url     : https://prove2.me/theorems/61fd1243-a221-51ec-8f57-fa06d5cdd11d
-- title:
--   Is Abelian Scheme Base Change Field And Comm
-- statement:
--   Definitions and structural lemmas for Is Abelian Scheme Base Change Field And Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeBaseChangeFieldAndComm.lean

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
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
namespace GlobalTheory.Published.AbVarRed
end GlobalTheory.Published.AbVarRed


