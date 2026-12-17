-- Prove2me | Definitions.hex_d1.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseOfFlagCpt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseOfFlagCpt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:57:07.963005+00:00
-- url     : https://prove2.me/theorems/d1822b71-a772-5a7b-81b0-4b9b8ac6a7ac
-- title:
--   Exists Base Of Flag Cpt
-- statement:
--   Definitions and structural lemmas for Exists Base Of Flag Cpt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBaseOfFlagCpt.lean

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_df.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyConnectedComponentGenericFibreStatement
import Definitions.hex_ed.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlagStatement
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentRefinesLieFramesGradedStatement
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


