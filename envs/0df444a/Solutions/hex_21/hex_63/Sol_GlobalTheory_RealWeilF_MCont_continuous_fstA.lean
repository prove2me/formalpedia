-- Prove2me | solution 1 for GlobalTheory.RealWeilF.MCont.continuous_fstA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:50:20.168163+00:00
-- url     : https://prove2.me/submissions/d8d33f64-22e4-40bd-b37c-3d2c5cf83b61

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_79.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicActionRealCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RealWeilF GlobalTheory.RealWeilF.MCont
namespace GlobalTheory.RealWeilF.MCont
theorem _root_.solution (F : Type) [Field F] [NumberField F] : Continuous (fstA F) := continuous_fst
end GlobalTheory.RealWeilF.MCont
