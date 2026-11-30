-- Prove2me | Definitions.hex_e5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureRightInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureRightInvariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:13:37.499936+00:00
-- url     : https://prove2.me/theorems/e5f19051-b8aa-46c2-9359-b86f59bef407
-- title:
--   Quotient Measure Right Invariant
-- statement:
--   Definitions and structural lemmas for Quotient Measure Right Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureRightInvariant.lean

import Mathlib
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.QuotRightInv
open PI
end GlobalTheory.QuotRightInv


