-- Prove2me | solution 1 for PI.AprimeInfW.xi_SS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:15:46.3204+00:00
-- url     : https://prove2.me/submissions/64f4c1ba-85b0-4465-842f-72d58b1d3e05

import Mathlib
import Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
import Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq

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
open MeasureTheory Matrix
variable {n k m : ℕ} (ε : Fin n → Bool) (S : Finset (Fin n)) (eS : Fin k ≃ {i // i ∈ S})
  (eU : Fin m ≃ {i // i ∉ S}) {η : Type} [Fintype η] (H : EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
namespace PI.AprimeInfW
theorem _root_.solution (z) (a b : Fin k) : xiF ε S eS eU H z (eS a) (eS b) = 0 := by
  simp [xiF, (eS a).2, (eS b).2]
end PI.AprimeInfW
