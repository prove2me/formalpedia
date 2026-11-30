-- Prove2me | solution 1 for GlobalTheory.UnipApprox.herm_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:42:47.52505+00:00
-- url     : https://prove2.me/submissions/1995bf07-2025-40a0-ae7c-e4bff3880e4e

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)
namespace GlobalTheory.UnipApprox
theorem _root_.solution {A : Type} [CommRing A] {s : A →+* A} (ι : I.E →+* A)
    (h : ∀ a, ι (starRingEnd I.E a) = s (ι a)) : cT s (I.J.map ι) = I.J.map ι := by
  ext i j
  have : starRingEnd I.E (I.J j i) = I.J i j := congrFun (congrFun I.J_herm i) j
  change s (ι (I.J j i)) = ι (I.J i j)
  rw [← h, this]
end GlobalTheory.UnipApprox
