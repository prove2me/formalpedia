-- Prove2me | Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeLocal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:45:41.567561+00:00
-- url     : https://prove2.me/theorems/08e9db47-43fd-4fa2-83a2-9c79c51ca1c1
-- title:
--   PChart Change Local
-- statement:
--   Definitions and structural lemmas for PChart Change Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeLocal.lean

import Mathlib
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_30.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeLocal
import Definitions.hex_90.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPosPartLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
def ChartChangeLocalOnZero.Statement : Prop :=
  ∀ (n d : ℕ) (J J' : Ideal (MvPolynomial (Fin n) ℂ)) (A A' : Matrix (Fin d) (Fin n) ℂ)
    (u u' : Fin n → ℂ) (U U' : Set (Fin n → ℂ)) (Φ Ψ : (Fin n → ℂ) → Fin n → ℂ)
    (f f' : (Fin n → ℂ) → ℝ) (φ φ' : Fin d → (Fin n → ℂ) → ℝ) (c : Fin d → ℝ)
    (g : Fin d → (Fin n → ℂ) → ℂ) (x' : Fin n → ℂ),
    IsOpen U → IsOpen U' → zeroSet J \ {x | linEval u x = 0} ⊆ U →
    zeroSet J' \ {x | linEval u' x = 0} ⊆ U' →
    DifferentiableOn ℂ Φ U' → DifferentiableOn ℂ Ψ U →
    Set.MapsTo Φ (zeroSet J' \ {x | linEval u' x = 0}) (zeroSet J \ {x | linEval u x = 0}) →
    Set.MapsTo Ψ (zeroSet J \ {x | linEval u x = 0}) (zeroSet J' \ {x | linEval u' x = 0}) →
    (∀ x ∈ zeroSet J' \ {x | linEval u' x = 0}, Ψ (Φ x) = x) →
    (∀ x ∈ zeroSet J \ {x | linEval u x = 0}, Φ (Ψ x) = x) →
    Measurable f → Measurable f' → (∀ x ∈ zeroSet J' \ {x | linEval u' x = 0}, f' x = f (Φ x)) →
    (∀ k, SmoothNear (zeroSet J) (φ k)) → (∀ k, SmoothNear (zeroSet J') (φ' k)) →
    (∀ k, DifferentiableOn ℂ (g k) U') → (∀ k, ∀ x ∈ U', g k x ≠ 0) →
    (∀ k, ∀ x ∈ U', φ' k x = φ k (Φ x) + c k * Real.log ‖g k x‖) →
    x' ∈ zeroSet J' → linEval u' x' ≠ 0 → (∃ s', IsSheetAt J' A' x' s') →
    (∃ s, IsSheetAt J A (Φ x') s) →
      ∃ W' : Set (Fin n → ℂ), IsOpen W' ∧ x' ∈ W' ∧
        ∀ E' : Set (Fin n → ℂ), MeasurableSet E' → E' ⊆ W' →
          ∫⁻ y, ENNReal.ofReal (chartPosDens J' A' (E'.indicator f') φ' y) =
            ∫⁻ y, ENNReal.ofReal (chartPosDens J A ((Φ '' (E' ∩ zeroSet J')).indicator f) φ y)
namespace ChartChangeLocalOnZero
variable {D : ℕ}
end ChartChangeLocalOnZero
end
end GroundTheory.Heights₂.Heights


