-- Prove2me | solution 1 for Formalism.REAL.lie_derivative_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T14:00:10.32957+00:00
-- url     : https://prove2.me/submissions/9bd113a2-bae6-47fd-98de-931cd793b44f

import Definitions.hex_d9.hex_19.Def_Formalism_RealPlaceAnalysis_SmoothVectorGrowthBound
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_d7.hex_69.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CasComm
import Definitions.hex_6e.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SmoothOnGroupSum
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Theorems.hex_6a.hex_67.Thm_Formalism_REAL_real_part_single_swap
import Theorems.hex_3c.hex_c0.Thm_Formalism_REAL_imaginary_part_single_swap
import Theorems.hex_00.hex_5a.Thm_Formalism_REAL_right_derivative_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ENNReal
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.REAL
theorem _root_.solution {f : Matrix (Fin n) (Fin n) ℂ → ℂ} (a b : Fin n) {g : Matrix (Fin n) (Fin n) ℂ}
    (hf : SmoothOnG ε f) (hg : inUJ ε g) :
    Eab ε b a f g = -((sgn ε a b : ℝ) : ℂ) * Rd (cpart1 ε (Matrix.single a b 1)) f g +
      Complex.I * (((sgn ε a b : ℝ) : ℂ) * Rd (cpart2 ε (Matrix.single a b 1)) f g) := by
  rw [lie_derivative_def, real_part_single_swap, imaginary_part_single_swap,
    (right_derivative_linear n ε f f _ _ (-(sgn ε a b)) 0 g hf hf (real_part_single_mem ε a b) (real_part_single_mem ε a b) hg).2.1,
    (right_derivative_linear n ε f f _ _ (sgn ε a b) 0 g hf hf (imaginary_part_single_mem ε a b) (imaginary_part_single_mem ε a b) hg).2.1]
  push_cast; ring
end Formalism.REAL
