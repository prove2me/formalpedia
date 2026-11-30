-- Prove2me | solution 1 for GlobalTheory.UnipApprox.exists_sub_mem_intM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:18:32.072469+00:00
-- url     : https://prove2.me/submissions/b69b59f6-a04a-439d-9799-a5c627f0c42c

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_00.hex_66.Thm_GlobalTheory_UnipApprox_exists_sub_mem_int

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
theorem _root_.solution (x : Matrix (Fin I.n) (Fin I.n) (Bf I)) :
    ∃ y : Matrix (Fin I.n) (Fin I.n) I.E, x - y.map (inc I) ∈ intM I := by
  choose y hy using fun i j => exists_sub_mem_int I.F I.E (x i j)
  exact ⟨Matrix.of y, hy⟩
end GlobalTheory.UnipApprox
