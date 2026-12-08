-- Prove2me | Definitions.hex_8f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingGrowthExponent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingGrowthExponent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T02:11:54.317499+00:00
-- url     : https://prove2.me/theorems/8f1ae4cd-00da-5b60-9515-4340b2bc040c
-- title:
--   Smoothing Growth Exponent
-- statement:
--   Definitions and structural lemmas for Smoothing Growth Exponent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothingGrowthExponent.lean

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_25.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
namespace GlobalTheory.AutGrowth
end GlobalTheory.AutGrowth


