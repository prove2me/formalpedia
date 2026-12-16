-- Prove2me | Definitions.hex_4f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelEighthPowerGaloisExtStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelEighthPowerGaloisExtStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:28:29.096329+00:00
-- url     : https://prove2.me/theorems/4f960fa7-d1ca-578c-b345-978fac85d4a9
-- title:
--   Exists Symplectic Level Eighth Power Galois Ext Statement
-- statement:
--   Definitions and structural lemmas for Exists Symplectic Level Eighth Power Galois Ext Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLevelEighthPowerGaloisExtStatement.lean

import Mathlib
import Definitions.hex_f7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelEighthPowerGaloisExt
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


