-- Prove2me | solution 1 for GlobalTheory.SmoothConv.uMat_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:19.015715+00:00
-- url     : https://prove2.me/submissions/6cb7e840-99b7-41fb-90e2-559487f8ff00

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_6a.hex_a6.Thm_GlobalTheory_SmoothConv_inUJ_iff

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
namespace GlobalTheory.SmoothConv
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (g : UJ ε) : uMat g⁻¹ = adj ε (uMat g) := by
  have h1 : adj ε (uMat g) * uMat g = 1 := (inUJ_iff ε _).1 g.2
  have h2 : uMat g * uMat g⁻¹ = 1 := by
    have : uMat g * uMat g⁻¹ = uMat (g * g⁻¹) := rfl
    rw [this, mul_inv_cancel]; rfl
  calc uMat g⁻¹ = adj ε (uMat g) * uMat g * uMat g⁻¹ := by rw [h1, one_mul]
    _ = _ := by rw [mul_assoc, h2, mul_one]
end GlobalTheory.SmoothConv
