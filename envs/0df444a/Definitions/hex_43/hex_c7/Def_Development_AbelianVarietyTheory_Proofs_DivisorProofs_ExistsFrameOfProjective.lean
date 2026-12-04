-- Prove2me | Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:15:06.552895+00:00
-- url     : https://prove2.me/theorems/43c725d9-32a9-571a-b3fe-e0289a163d3c
-- title:
--   Exists Frame Of Projective
-- statement:
--   Definitions and structural lemmas for Exists Frame Of Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameOfProjective.lean

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM resM_resM resM_self)
namespace GlobalTheory.VB.Summand
variable {X : Scheme.{0}} {F G : X.Modules} {U : X.Opens}
end GlobalTheory.VB.Summand


