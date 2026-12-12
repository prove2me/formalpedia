-- Prove2me | Definitions.hex_1d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationFactorPairingIsoPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationFactorPairingIsoPullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:32:57.834465+00:00
-- url     : https://prove2.me/theorems/1de04712-8bf2-591c-9620-40f4b0890fa3
-- title:
--   Exists Degeneration Factor Pairing Iso Pullback Statement
-- statement:
--   Definitions and structural lemmas for Exists Degeneration Factor Pairing Iso Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDegenerationFactorPairingIsoPullbackStatement.lean

import Mathlib
import Definitions.hex_4f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationFactorPairingIsoPullback
import Mathlib
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_0c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CFxi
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


