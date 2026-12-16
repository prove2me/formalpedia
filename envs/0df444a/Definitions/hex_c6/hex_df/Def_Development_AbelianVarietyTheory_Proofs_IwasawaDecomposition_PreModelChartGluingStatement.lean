-- Prove2me | Definitions.hex_c6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:03:49.597625+00:00
-- url     : https://prove2.me/theorems/c6df1672-83a8-5392-8399-26943af18fbe
-- title:
--   Pre Model Chart Gluing Statement
-- statement:
--   Definitions and structural lemmas for Pre Model Chart Gluing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartGluingStatement.lean

import Mathlib
import Definitions.hex_fc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluing
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)


