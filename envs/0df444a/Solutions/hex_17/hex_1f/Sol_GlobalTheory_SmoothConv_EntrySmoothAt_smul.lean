-- Prove2me | solution 1 for GlobalTheory.SmoothConv.EntrySmoothAt.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:20:34.209386+00:00
-- url     : https://prove2.me/submissions/394d581a-ba9b-46cb-9c89-7ee4884c3329

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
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
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
variable {f g : P → Matrix (Fin n) (Fin n) ℂ} {x : P}
namespace GlobalTheory.SmoothConv
namespace EntrySmoothAt
theorem _root_.solution (c : ℂ) (hf : EntrySmoothAt f x) :
    EntrySmoothAt (fun y => c • f y) x := fun i j => contDiffAt_const.mul (hf i j)
end EntrySmoothAt
end GlobalTheory.SmoothConv
