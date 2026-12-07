-- Prove2me | Definitions.hex_a1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T19:29:17.872638+00:00
-- url     : https://prove2.me/theorems/a1a909ec-1c41-5700-beb6-07e7741d5c05
-- title:
--   Weyl Lemma Mollified Harmonic Statement
-- statement:
--   Definitions and structural lemmas for Weyl Lemma Mollified Harmonic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonicStatement.lean

import Mathlib
import Definitions.hex_e6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonic
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology


