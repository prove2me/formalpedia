-- Prove2me | Definitions.hex_f5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeeperPointIntegralClosureGaloisStalkStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeeperPointIntegralClosureGaloisStalkStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:13:17.509654+00:00
-- url     : https://prove2.me/theorems/f5881199-6234-5be8-8225-896262e7672c
-- title:
--   Exists Deeper Point Integral Closure Galois Stalk Statement
-- statement:
--   Definitions and structural lemmas for Exists Deeper Point Integral Closure Galois Stalk Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeeperPointIntegralClosureGaloisStalkStatement.lean

import Mathlib
import Definitions.hex_2c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeeperPointIntegralClosureGaloisStalk
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


