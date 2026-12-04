-- Prove2me | Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAmplitudeFactorNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAmplitudeFactorNonneg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:38:51.211477+00:00
-- url     : https://prove2.me/theorems/e7d53c21-76ea-5a20-9a8a-aad2b196c8d5
-- title:
--   Term Amplitude Factor Nonneg
-- statement:
--   Definitions and structural lemmas for Term Amplitude Factor Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermAmplitudeFactorNonneg.lean

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeAsm


