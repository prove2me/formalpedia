-- Prove2me | Definitions.hex_7a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximateGermMemCartierIdealModMaxPowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximateGermMemCartierIdealModMaxPowStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:17.909619+00:00
-- url     : https://prove2.me/theorems/7a49a948-9f68-5117-9c36-3267437e9ff1
-- title:
--   Approximate Germ Mem Cartier Ideal Mod Max Pow Statement
-- statement:
--   Definitions and structural lemmas for Approximate Germ Mem Cartier Ideal Mod Max Pow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproximateGermMemCartierIdealModMaxPowStatement.lean

import Mathlib
import Definitions.hex_a2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximateGermMemCartierIdealModMaxPow
import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_8f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonUnitAtOfNotIsUnit
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IzumiBoundModPrincipalIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor


