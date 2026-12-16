-- Prove2me | Definitions.hex_5a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductUniformisedGroupsSumDataStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductUniformisedGroupsSumDataStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:19:44.688811+00:00
-- url     : https://prove2.me/theorems/5a7fb7d3-df68-5bfa-823f-8c49ab2d4bac
-- title:
--   Product Uniformised Groups Sum Data Statement
-- statement:
--   Definitions and structural lemmas for Product Uniformised Groups Sum Data Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductUniformisedGroupsSumDataStatement.lean

import Mathlib
import Definitions.hex_2c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductUniformisedGroupsSumData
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


