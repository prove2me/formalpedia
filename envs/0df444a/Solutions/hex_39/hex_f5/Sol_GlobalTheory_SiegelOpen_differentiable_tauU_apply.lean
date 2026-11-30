-- Prove2me | solution 1 for GlobalTheory.SiegelOpen.differentiable_tauU_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:55.597039+00:00
-- url     : https://prove2.me/submissions/57e92688-1374-46f5-b573-088b1a94f974

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected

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
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory
namespace GlobalTheory.SiegelOpen
theorem _root_.solution (g : ℕ) (i j : Fin g) :
    Differentiable ℂ (fun s : symMat g => tauU s i j) :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => Fin g → ℂ) i)).comp
      (Submodule.subtypeL (symMat g))).differentiable
end GlobalTheory.SiegelOpen
