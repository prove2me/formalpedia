-- Prove2me | Definitions.hex_8f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumInsertKilledCoordinateComp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumInsertKilledCoordinateComp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:18:16.61892+00:00
-- url     : https://prove2.me/theorems/8fe602c9-a5a6-5684-ad67-362720648567
-- title:
--   Partial Sum Insert Killed Coordinate Comp
-- statement:
--   Definitions and structural lemmas for Partial Sum Insert Killed Coordinate Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialSumInsertKilledCoordinateComp.lean

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
namespace GlobalTheory.MumProd.PsumCancel
end GlobalTheory.MumProd.PsumCancel


