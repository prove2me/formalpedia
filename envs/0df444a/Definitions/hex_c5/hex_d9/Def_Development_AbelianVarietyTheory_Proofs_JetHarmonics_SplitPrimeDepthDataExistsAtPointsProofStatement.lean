-- Prove2me | Definitions.hex_c5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthDataExistsAtPointsProofStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthDataExistsAtPointsProofStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:10:31.921975+00:00
-- url     : https://prove2.me/theorems/c5d9fab7-93ea-50da-8c4e-b8d5cd98f25c
-- title:
--   Split Prime Depth Data Exists At Points Proof Statement
-- statement:
--   Definitions and structural lemmas for Split Prime Depth Data Exists At Points Proof Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitPrimeDepthDataExistsAtPointsProofStatement.lean

import Mathlib
import Definitions.hex_d0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthDataExistsAtPointsProof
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


