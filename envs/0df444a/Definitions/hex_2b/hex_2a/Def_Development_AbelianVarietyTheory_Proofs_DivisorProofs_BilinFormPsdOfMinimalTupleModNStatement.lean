-- Prove2me | Definitions.hex_2b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BilinFormPsdOfMinimalTupleModNStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BilinFormPsdOfMinimalTupleModNStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:14:40.522303+00:00
-- url     : https://prove2.me/theorems/2b2a35ab-75d1-5a1f-9a71-43cd4e4aeaba
-- title:
--   Bilin Form Psd Of Minimal Tuple Mod NStatement
-- statement:
--   Definitions and structural lemmas for Bilin Form Psd Of Minimal Tuple Mod NStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BilinFormPsdOfMinimalTupleModNStatement.lean

import Mathlib
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BilinFormPsdOfMinimalTupleModN
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


