-- Prove2me | Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartCompatibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartCompatibleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:03:00.997259+00:00
-- url     : https://prove2.me/theorems/1be21eff-0496-5adc-b698-98f80715275d
-- title:
--   Pre Model Chart Compatible Statement
-- statement:
--   Definitions and structural lemmas for Pre Model Chart Compatible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartCompatibleStatement.lean

import Mathlib
import Definitions.hex_a0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartCompatible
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


