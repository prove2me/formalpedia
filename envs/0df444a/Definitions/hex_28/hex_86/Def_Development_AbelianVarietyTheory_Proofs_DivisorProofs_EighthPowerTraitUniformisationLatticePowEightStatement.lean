-- Prove2me | Definitions.hex_28.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerTraitUniformisationLatticePowEightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerTraitUniformisationLatticePowEightStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T23:28:13.26627+00:00
-- url     : https://prove2.me/theorems/2886c22d-7030-50f8-9141-4a3a214c2ac7
-- title:
--   Eighth Power Trait Uniformisation Lattice Pow Eight Statement
-- statement:
--   Definitions and structural lemmas for Eighth Power Trait Uniformisation Lattice Pow Eight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerTraitUniformisationLatticePowEightStatement.lean

import Mathlib
import Definitions.hex_b1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerTraitUniformisationLatticePowEight
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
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
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Poinc Formalism.L2.Pj


