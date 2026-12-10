-- Prove2me | Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitGenericPointMemCompactFlagSpaceOpenPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitGenericPointMemCompactFlagSpaceOpenPartStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T15:09:01.640682+00:00
-- url     : https://prove2.me/theorems/cbbb03d0-8e71-5713-ab74-1a9123542079
-- title:
--   Trait Generic Point Mem Compact Flag Space Open Part Statement
-- statement:
--   Definitions and structural lemmas for Trait Generic Point Mem Compact Flag Space Open Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitGenericPointMemCompactFlagSpaceOpenPartStatement.lean

import Mathlib
import Definitions.hex_73.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitGenericPointMemCompactFlagSpaceOpenPart
import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp


