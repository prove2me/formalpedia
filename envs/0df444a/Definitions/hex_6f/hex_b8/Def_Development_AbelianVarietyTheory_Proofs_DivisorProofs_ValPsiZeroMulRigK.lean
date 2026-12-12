-- Prove2me | Definitions.hex_6f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValPsiZeroMulRigK
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValPsiZeroMulRigK
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:20:39.134802+00:00
-- url     : https://prove2.me/theorems/6fb81fa6-21ab-5a57-afc9-ef305bf61b92
-- title:
--   Val Psi Zero Mul Rig K
-- statement:
--   Definitions and structural lemmas for Val Psi Zero Mul Rig K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValPsiZeroMulRigK.lean

import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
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
open GlobalTheory.MumFam GlobalTheory.MumProd
noncomputable section
namespace GlobalTheory.MumFam
end GlobalTheory.MumFam


