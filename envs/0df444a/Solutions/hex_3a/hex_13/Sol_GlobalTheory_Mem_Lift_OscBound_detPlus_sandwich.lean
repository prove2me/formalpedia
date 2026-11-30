-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.detPlus_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:09:35.059858+00:00
-- url     : https://prove2.me/submissions/c23fa6d2-f4b6-42a7-8100-a73ee371ea59

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.OscBound
open GlobalTheory.RealWeil.Osc GlobalTheory.RealWeil.UnitaryOsc
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Mem.Lift.OscBound
theorem _root_.solution (s A A' M : Matrix ι ι ℂ) : dP s (A * M * A') =
    (Matrix.of (sand ((1 / 2 : ℂ) • ((1 + s) * A)) A' (Matrix.of.symm M) +
      Matrix.of.symm ((1 / 2 : ℂ) • (1 - s)))).det := by
  change _ = (((1 / 2 : ℂ) • ((1 + s) * A)) * M * A' + (1 / 2 : ℂ) • (1 - s)).det
  simp only [dP, smul_mul_assoc, mul_assoc]
end GlobalTheory.Mem.Lift.OscBound
