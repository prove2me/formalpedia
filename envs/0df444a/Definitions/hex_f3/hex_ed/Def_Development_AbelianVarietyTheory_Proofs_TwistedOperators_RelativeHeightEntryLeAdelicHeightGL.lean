-- Prove2me | Definitions.hex_f3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeHeightEntryLeAdelicHeightGL
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeHeightEntryLeAdelicHeightGL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:42:30.960056+00:00
-- url     : https://prove2.me/theorems/f3edd696-db8b-5d02-99dd-ae57de244347
-- title:
--   Relative Height Entry Le Adelic Height GL
-- statement:
--   Definitions and structural lemmas for Relative Height Entry Le Adelic Height GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeHeightEntryLeAdelicHeightGL.lean

import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace GlobalTheory.RatCount
open GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal
end GlobalTheory.RatCount


