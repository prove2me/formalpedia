-- Prove2me | solution 1 for GlobalTheory.CapelliCoef.IsCoef.smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:01:48.188628+00:00
-- url     : https://prove2.me/submissions/f095bb0f-6f4e-4e2a-a091-8e52d484dcfc

import Mathlib
import Definitions.hex_a3.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_Smooth
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVecUnitaryModule
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Theorems.hex_43.hex_82.Thm_PI_UnitaryGroupMassFormula_CapelliEig_coef_smoothOnGV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.SmoothVecMod
noncomputable section
open GlobalTheory GlobalTheory.CapelliCoef
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.CapelliCoef
namespace IsCoef
theorem _root_.solution {P : H →L[ℂ] Wp} {B : Wq →ₗ[ℂ] smoothVec ε σ}
    {f : Matrix (Fin n) (Fin n) ℂ → (Wq →L[ℂ] Wp)} (h : IsCoef ε σ P B f) : SmoothOnGV ε f :=
  smooth_congr (PI.UnitaryGroupMassFormula.CapelliEig.coef_smoothOnGV ε σ P
    (LinearMap.toContinuousLinearMap ((smoothVec ε σ).subtype ∘ₗ B)) fun w => (B w).2)
    fun g hg => ContinuousLinearMap.ext fun w => h g hg w
end IsCoef
end GlobalTheory.CapelliCoef
