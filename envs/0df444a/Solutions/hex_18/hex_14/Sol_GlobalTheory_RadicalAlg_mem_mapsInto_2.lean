-- Prove2me | solution 2 for GlobalTheory.RadicalAlg.mem_mapsInto
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:39:45.004405+00:00
-- url     : https://prove2.me/submissions/50d39e60-ee17-4f7d-9b77-039dd07bccb6

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
omit [FiniteDimensional K V]
theorem solution {U T : Submodule K V} {X : V →ₗ[K] V} :
    X ∈ mapsInto U T ↔ ∀ y ∈ U, X y ∈ T := by 
  exact Iff.rfl
