-- Prove2me | solution 1 for PI.PolynomialProperness.GN.entry_le_gN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:12:21.779717+00:00
-- url     : https://prove2.me/submissions/51316e12-0db5-4103-8909-068c9101429d

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Theorems.hex_e8.hex_53.Thm_PI_PolynomialProperness_GN_gN_eq
import Theorems.hex_cb.hex_f6.Thm_PI_PolynomialProperness_GN_normSq_le_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open PI PI.PolynomialProperness PI.PolynomialProperness.GN
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace PI.PolynomialProperness.GN
theorem _root_.solution {k r : ℕ} (g : B.Mat k r) (i j : Fin (2 * r + k + 1)) : ‖g i j‖ ≤ B.gN g := by
  rw [gN_eq, Complex.norm_def]
  exact Real.sqrt_le_sqrt (normSq_le_hs g i j)
end PI.PolynomialProperness.GN
