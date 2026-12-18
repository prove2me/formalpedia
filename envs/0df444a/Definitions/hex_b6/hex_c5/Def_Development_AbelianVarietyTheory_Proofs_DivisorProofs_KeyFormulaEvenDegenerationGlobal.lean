-- Prove2me | Definitions.hex_b6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaEvenDegenerationGlobal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaEvenDegenerationGlobal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:57:03.459842+00:00
-- url     : https://prove2.me/theorems/b6c5e63f-20d5-573b-8b96-8a4284802fd4
-- title:
--   Key Formula Even Degeneration Global
-- statement:
--   Definitions and structural lemmas for Key Formula Even Degeneration Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyFormulaEvenDegenerationGlobal.lean

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_3a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFamOne
import Definitions.hex_79.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaEvenDegenerationGlobalOfLocalUnitsStatement
import Definitions.hex_ef.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaUnitOverNormalBaseOfFamilyUnitOfTraitsStatement
import Definitions.hex_32.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUnitTraitsOfUniformisedTraitsStatement
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUnitUniformisedOfAbsValueOneStatement
import Definitions.hex_70.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUniformisedFourierFrameAbsOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.KeyEvenClosing
end GlobalTheory.KeyEvenClosing


