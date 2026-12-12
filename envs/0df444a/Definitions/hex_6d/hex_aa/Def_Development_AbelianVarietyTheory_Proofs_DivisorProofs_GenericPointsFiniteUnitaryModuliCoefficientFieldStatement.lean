-- Prove2me | Definitions.hex_6d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointsFiniteUnitaryModuliCoefficientFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointsFiniteUnitaryModuliCoefficientFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:50:01.243108+00:00
-- url     : https://prove2.me/theorems/6daa3def-252f-5b12-b611-194f542362db
-- title:
--   Generic Points Finite Unitary Moduli Coefficient Field Statement
-- statement:
--   Definitions and structural lemmas for Generic Points Finite Unitary Moduli Coefficient Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointsFiniteUnitaryModuliCoefficientFieldStatement.lean

import Mathlib
import Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointsFiniteUnitaryModuliCoefficientField
import Mathlib
import Definitions.hex_c8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.ZH GlobalTheory.UPoinc GlobalTheory.UCovSep
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


