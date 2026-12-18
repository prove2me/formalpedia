-- Prove2me | Definitions.hex_8d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitChartGenericFibresSameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitChartGenericFibresSameStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T05:16:33.139114+00:00
-- url     : https://prove2.me/theorems/8da7c308-86db-51ee-9cbe-db89eacd7ce2
-- title:
--   Trait Chart Generic Fibres Same Statement
-- statement:
--   Definitions and structural lemmas for Trait Chart Generic Fibres Same Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitChartGenericFibresSameStatement.lean

import Mathlib
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitChartGenericFibresSame
import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_28.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullData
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


