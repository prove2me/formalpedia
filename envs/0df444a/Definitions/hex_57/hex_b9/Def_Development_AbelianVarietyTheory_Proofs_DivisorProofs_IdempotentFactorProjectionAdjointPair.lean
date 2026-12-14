-- Prove2me | Definitions.hex_57.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorProjectionAdjointPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorProjectionAdjointPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:02:16.34122+00:00
-- url     : https://prove2.me/theorems/57b93f4d-2a51-5e70-bab9-9d013231ce81
-- title:
--   Idempotent Factor Projection Adjoint Pair
-- statement:
--   Definitions and structural lemmas for Idempotent Factor Projection Adjoint Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentFactorProjectionAdjointPair.lean

import Mathlib
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_0c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CFxi
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingInvolutionActionGivesPolarisedAdjointPairStatement
import Definitions.hex_1d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationFactorPairingIsoPullbackStatement
import Definitions.hex_f9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfTwistedAdjointCompStatement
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
end GlobalTheory.MumFam.FactorAdj


