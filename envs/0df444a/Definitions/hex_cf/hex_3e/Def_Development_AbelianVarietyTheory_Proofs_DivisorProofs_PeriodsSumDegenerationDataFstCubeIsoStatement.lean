-- Prove2me | Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSumDegenerationDataFstCubeIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSumDegenerationDataFstCubeIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:37:57.112654+00:00
-- url     : https://prove2.me/theorems/cf3e7045-cc20-564c-b270-9ecc7c1479a1
-- title:
--   Periods Sum Degeneration Data Fst Cube Iso Statement
-- statement:
--   Definitions and structural lemmas for Periods Sum Degeneration Data Fst Cube Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSumDegenerationDataFstCubeIsoStatement.lean

import Mathlib
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSumDegenerationDataFstCubeIso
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


