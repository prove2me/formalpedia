-- Prove2me | Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentBaseMapOfFunctionFields
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentBaseMapOfFunctionFields
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:53:11.40664+00:00
-- url     : https://prove2.me/theorems/71ed7e17-bfff-56b2-a622-e35ddb71021c
-- title:
--   Flag Space Component Base Map Of Function Fields
-- statement:
--   Definitions and structural lemmas for Flag Space Component Base Map Of Function Fields, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagSpaceComponentBaseMapOfFunctionFields.lean

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_dc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyFlagRefinementBundleOfGoodModel
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam
  GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical


