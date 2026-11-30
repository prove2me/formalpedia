-- Prove2me | Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlacesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:37.275326+00:00
-- url     : https://prove2.me/theorems/9aa3e719-71f7-4d3d-a14a-113d3802677d
-- title:
--   Block Prod Mem At Self Conj Places Statement
-- statement:
--   Definitions and structural lemmas for Block Prod Mem At Self Conj Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlacesStatement.lean

import Mathlib
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ


