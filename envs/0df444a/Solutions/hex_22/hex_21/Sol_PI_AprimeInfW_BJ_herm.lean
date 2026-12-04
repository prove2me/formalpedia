-- Prove2me | solution 1 for PI.AprimeInfW.BJ_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:41.655552+00:00
-- url     : https://prove2.me/submissions/04605684-cd18-4241-a18e-5a9db4b0f1cf

import Mathlib
import Definitions.hex_c9.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfWitt
import Definitions.hex_41.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PerpPosV
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_2e.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianDiagonalization_ExistsOrthogonalFamily
import Definitions.hex_27.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExistsOrthonormalPerp
import Theorems.hex_a4.hex_87.Thm_PI_AprimeInfW_BJ_sum
import Theorems.hex_a1.hex_59.Thm_PI_AprimeInfW_dJ_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open Matrix Finset
variable {n : ℕ} (ε : Fin n → Bool)
namespace PI.AprimeInfW
theorem _root_.solution (x y : Fin n → ℂ) : star (BJ ε x y) = BJ ε y x := by
  rw [BJ_sum, BJ_sum, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul', star_mul', star_star, dJ_star]
  ring
end PI.AprimeInfW
