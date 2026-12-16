-- Prove2me | Definitions.hex_3b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValuesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:05:58.229482+00:00
-- url     : https://prove2.me/theorems/3b8b77b3-3921-5cb1-a349-e051354290c1
-- title:
--   Pre Model Chart Values Statement
-- statement:
--   Definitions and structural lemmas for Pre Model Chart Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartValuesStatement.lean

import Mathlib
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValues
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


