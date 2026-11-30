-- Prove2me | Definitions.hex_6d.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:14:08.685701+00:00
-- url     : https://prove2.me/theorems/6df38dde-90ad-51bd-a03f-f363b1cef4ea
-- title:
--   Statements Chart Energy Diagonal
-- statement:
--   Definitions and structural lemmas for Statements Chart Energy Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsChartEnergyDiagonal.lean

import Mathlib
import Definitions.hex_ff.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergy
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
open ReciprocityTheory.ChartRestriction.G.Geo Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
def ChartEnergyDiagonal.Statement : Prop :=
  ∀ (e : ℕ) (l : Fin (e + 1) → ℝ), (∀ j, 0 < l j) →
    ∑ k ∈ Finset.range (e + 1),
        chartMixedEnergy (Matrix.diagonal fun j => (l j : ℂ)) (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ) k =
      1 / 2 * (∑ j, Real.log (l j)) * chartMass (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ)
example : ∀ j, 0 < (![4, 1] : Fin (1 + 1) → ℝ) j := fun j => by fin_cases j <;> norm_num
example (e : ℕ) (l : Fin (e + 1) → ℝ) (hl : ∀ j, 0 < l j) :
    (Matrix.diagonal fun j => (l j : ℂ)).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun j => by simpa using hl j
end
end GroundTheory.Heights₂.Heights


