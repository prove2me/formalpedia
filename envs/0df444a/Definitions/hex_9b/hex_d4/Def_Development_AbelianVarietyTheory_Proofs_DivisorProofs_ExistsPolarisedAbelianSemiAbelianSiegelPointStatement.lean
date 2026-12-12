-- Prove2me | Definitions.hex_9b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisedAbelianSemiAbelianSiegelPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisedAbelianSemiAbelianSiegelPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:33:24.845539+00:00
-- url     : https://prove2.me/theorems/9bd47396-86b1-5bf0-8707-ad85b9d6f9b3
-- title:
--   Exists Polarised Abelian Semi Abelian Siegel Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Polarised Abelian Semi Abelian Siegel Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarisedAbelianSemiAbelianSiegelPointStatement.lean

import Mathlib
import Definitions.hex_c3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisedAbelianSemiAbelianSiegelPoint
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


