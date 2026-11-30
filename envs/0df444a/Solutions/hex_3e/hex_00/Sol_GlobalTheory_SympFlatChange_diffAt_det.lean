-- Prove2me | solution 1 for GlobalTheory.SympFlatChange.diffAt_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:28.565254+00:00
-- url     : https://prove2.me/submissions/32c39143-2743-423d-8316-1b71bd5fd9fd

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
theorem _root_.solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : Type*} [Fintype n]
    [DecidableEq n] {A : F → Matrix n n ℝ} {x : F}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) :
    DifferentiableAt ℝ (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  fun_prop
end GlobalTheory.SympFlatChange
