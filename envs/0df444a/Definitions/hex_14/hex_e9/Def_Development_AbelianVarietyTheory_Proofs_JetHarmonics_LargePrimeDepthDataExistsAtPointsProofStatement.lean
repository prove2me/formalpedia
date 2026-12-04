-- Prove2me | Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimeDepthDataExistsAtPointsProofStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimeDepthDataExistsAtPointsProofStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:08:58.079152+00:00
-- url     : https://prove2.me/theorems/14e9afd6-6284-581d-af82-44da4ab776a8
-- title:
--   Large Prime Depth Data Exists At Points Proof Statement
-- statement:
--   Definitions and structural lemmas for Large Prime Depth Data Exists At Points Proof Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LargePrimeDepthDataExistsAtPointsProofStatement.lean

import Mathlib
import Definitions.hex_76.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimeDepthDataExistsAtPointsProof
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


