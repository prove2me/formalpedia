-- Prove2me | Definitions.hex_be.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepSpaceProps
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepSpaceProps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:04:30.961998+00:00
-- url     : https://prove2.me/theorems/becd1af8-4e3a-57a9-b410-d8b2ae968fc8
-- title:
--   Step Space Props
-- statement:
--   Definitions and structural lemmas for Step Space Props, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StepSpaceProps.lean

import Mathlib
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.StepLoc
open GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.StepLoc


