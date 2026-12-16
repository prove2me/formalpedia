-- Prove2me | Definitions.hex_2b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChevalleyCorrectionOverProperFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChevalleyCorrectionOverProperFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:28:13.7192+00:00
-- url     : https://prove2.me/theorems/2b46a658-ab73-5f77-902d-019a3f085654
-- title:
--   Exists Chevalley Correction Over Proper Fibre
-- statement:
--   Definitions and structural lemmas for Exists Chevalley Correction Over Proper Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChevalleyCorrectionOverProperFibre.lean

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_8f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonUnitAtOfNotIsUnit
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChevalleyExistsLeSupMaximalIdealPowOfAntitoneStatement
import Definitions.hex_7a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximateGermMemCartierIdealModMaxPowStatement
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMapFibreDivisibilityIdealCompletionLimitStatement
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


