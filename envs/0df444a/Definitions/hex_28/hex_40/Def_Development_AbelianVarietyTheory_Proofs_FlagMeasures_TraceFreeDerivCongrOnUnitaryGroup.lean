-- Prove2me | Definitions.hex_28.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroup
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroup
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T01:21:57.721119+00:00
-- url     : https://prove2.me/theorems/28405bea-19d4-5cb7-9164-6d5e0865534c
-- title:
--   Trace Free Deriv Congr On Unitary Group
-- statement:
--   Definitions and structural lemmas for Trace Free Deriv Congr On Unitary Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFreeDerivCongrOnUnitaryGroup.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.DSSU.Local
variable {n : ℕ}
end GlobalTheory.DSSU.Local


