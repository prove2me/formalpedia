-- Prove2me | Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsIsotropicStableSummandStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsIsotropicStableSummandStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T03:30:48.739323+00:00
-- url     : https://prove2.me/theorems/516ad5d1-8f67-5130-b48d-f1b45e1dab0c
-- title:
--   Harris Taylor Exists Isotropic Stable Summand Statement
-- statement:
--   Definitions and structural lemmas for Harris Taylor Exists Isotropic Stable Summand Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorExistsIsotropicStableSummandStatement.lean

import Mathlib
import Definitions.hex_a8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsIsotropicStableSummand
import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham


