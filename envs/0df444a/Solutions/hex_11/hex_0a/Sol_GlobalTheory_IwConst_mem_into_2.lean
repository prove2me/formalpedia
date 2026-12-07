-- Prove2me | solution 2 for GlobalTheory.IwConst.mem_into
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:59.055027+00:00
-- url     : https://prove2.me/submissions/7e74df84-6c1f-4684-84fc-d77f5829f188

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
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
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}
theorem solution {V V' : Submodule ℂ (Fin n → ℂ)} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ into V V' ↔ ∀ y ∈ V, X *ᵥ y ∈ V' := by 
  exact Iff.rfl
