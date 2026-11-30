-- Prove2me | solution 1 for GlobalTheory.SmoothConv.EntrySmoothAt.cay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:14.595803+00:00
-- url     : https://prove2.me/submissions/8d5f2e76-1d89-4b57-8d50-d54e2776130d

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_9d.hex_2a.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_add
import Theorems.hex_72.hex_57.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_sub
import Theorems.hex_2b.hex_9e.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_inv
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable {n : ℕ} (ε : Fin n → Bool)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → Matrix (Fin n) (Fin n) ℂ} {x : P}
namespace GlobalTheory.SmoothConv
namespace EntrySmoothAt
theorem _root_.solution (hf : EntrySmoothAt f x) (h : (1 + f x).det ≠ 0) :
    EntrySmoothAt (fun y => cay (f y)) x :=
  ((EntrySmoothAt.const _).sub hf).mul (((EntrySmoothAt.const _).add hf).inv h)
end EntrySmoothAt
end GlobalTheory.SmoothConv
