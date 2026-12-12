-- Prove2me | Definitions.hex_0c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CFxi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CFxi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:14:56.176309+00:00
-- url     : https://prove2.me/theorems/0ccbd008-8168-53f1-b46f-ac3de31e3466
-- title:
--   CFxi
-- statement:
--   Definitions and structural lemmas for CFxi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CFxi.lean

import Mathlib
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam
noncomputable section
namespace GlobalTheory.MumFam.FactorAdj
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R}
end GlobalTheory.MumFam.FactorAdj


