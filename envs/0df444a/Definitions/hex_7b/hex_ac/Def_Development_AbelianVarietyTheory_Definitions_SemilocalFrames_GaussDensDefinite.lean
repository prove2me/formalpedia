-- Prove2me | Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaussDensDefinite
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaussDensDefinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T08:03:41.770716+00:00
-- url     : https://prove2.me/theorems/7bace536-7d7f-5603-ab98-521e683082b7
-- title:
--   Gauss Dens Definite
-- statement:
--   Definitions and structural lemmas for Gauss Dens Definite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GaussDensDefinite.lean

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
namespace GlobalTheory.GaussMean.Test
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.AutInhab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end GlobalTheory.GaussMean.Test


