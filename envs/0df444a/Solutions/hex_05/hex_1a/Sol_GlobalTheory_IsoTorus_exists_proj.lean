-- Prove2me | solution 1 for GlobalTheory.IsoTorus.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:32:00.639621+00:00
-- url     : https://prove2.me/submissions/043fef44-2171-42f4-94b2-4fe23de8da2e

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_IsoTorus_exists_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.IsoTorus
variable {n : ℕ}
namespace GlobalTheory.IsoTorus
theorem _root_.solution (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ = P ∧ P * P = P ∧ ∀ x, x ∈ W ↔ P *ᵥ x = x := by
  obtain ⟨r, B, h1, h2⟩ := exists_frame W
  refine ⟨B * Bᴴ, by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], ?_, h2⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B Bᴴ, h1, Matrix.one_mul]
end GlobalTheory.IsoTorus
