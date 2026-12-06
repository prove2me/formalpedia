-- Prove2me | solution 1 for GlobalTheory.Mem.Isom.IsoMat.conjSm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:47:17.828807+00:00
-- url     : https://prove2.me/submissions/f6ad3984-785f-4b2f-b06e-1b243a9d3800

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEq
import Definitions.hex_82.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorCommutesIsometry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open GlobalTheory.Mem.Isom.IsoMat
variable {D : D7} {V V' : HSp D} (I : IsoMat V V') {θ : InfF D}
namespace GlobalTheory.Mem.Isom.IsoMat
theorem _root_.solution (hθ : IsInfFam θ) (f : Module.End ℂ (GlobalTheory.Mem.AutSpace.SmFun θ V)) (x : GlobalTheory.Mem.AutSpace.SmFun θ V) :
    I.conjSm hθ f (I.trSm hθ x) = I.trSm hθ (f x) := by
  show I.trSm hθ (f ((I.trSm hθ).symm (I.trSm hθ x))) = _
  rw [LinearEquiv.symm_apply_apply]
end GlobalTheory.Mem.Isom.IsoMat
