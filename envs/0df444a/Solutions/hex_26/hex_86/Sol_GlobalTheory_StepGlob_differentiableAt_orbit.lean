-- Prove2me | solution 1 for GlobalTheory.StepGlob.differentiableAt_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:30:57.618898+00:00
-- url     : https://prove2.me/submissions/4097c146-2502-4aba-9617-1d1a7d326f91

import Mathlib
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_3d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousMultilinearMapOfInnerProd
import Definitions.hex_3e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNormSqTensUpdate
import Definitions.hex_60.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtOrbitTens
import Definitions.hex_15.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepSpacePropsOfDiff
import Definitions.hex_48.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VPSubOfLocalBound
import Definitions.hex_00.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentiableAtOrbit
import Theorems.hex_5e.hex_d4.Thm_GlobalTheory_StepGlob_hasDerivAt_orbit_sum
import Theorems.hex_0f.hex_94.Thm_GlobalTheory_StepTens_stepSpan_le_of_differentiable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace (stepSpace IsDiffVec IsONFamily stepConst)
noncomputable section
open GlobalTheory GlobalTheory.StepGlob
variable (B : RowsAut)
variable {B} (hU : ∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v))
  (hd : ∀ v P, ∀ w ∈ stepSpace (B.I.ε v) (B.lam v) (B.σ v) P, IsDiffVec (B.I.ε v) (B.σ v) w)
include hU hd
namespace GlobalTheory.StepGlob
theorem _root_.solution {P : ℕ} (E : gInf B) {w : B.Hs} (hw : w ∈ VP B P) :
    DifferentiableAt ℝ (orbit B E w) 0 := by
  obtain ⟨k, u, hu, rfl⟩ := GlobalTheory.StepTens.stepSpan_le_of_differentiable B hU hd P w hw
  exact (hasDerivAt_orbit_sum hU hd E u hu).differentiableAt
end GlobalTheory.StepGlob
