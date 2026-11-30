-- Prove2me | Definitions.hex_31.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Monotone
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Monotone
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:38.307659+00:00
-- url     : https://prove2.me/theorems/3176ff5e-149b-4d8c-b35e-31a2b436e13e
-- title:
--   Monotone
-- statement:
--   Definitions and structural lemmas for Monotone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Monotone.lean

import Mathlib
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_d9.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPolyMaxLowerBound
import Definitions.hex_ab.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
import Definitions.hex_e9.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncTransfer
import Theorems.hex_cb.hex_f7.Thm_P2M_ReciprocityTheory_AnForm_A_polyMax_le__638c0d78514a
import Theorems.hex_14.hex_f0.Thm_P2M_ReciprocityTheory_AnForm_A_polyMax_mono__555a93f5b347
import Theorems.hex_a3.hex_d9.Thm_ReciprocityTheory_AnForm_A_le_polyMax
import Theorems.hex_a0.hex_8f.Thm_ReciprocityTheory_AnForm_A_mollify_thm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric Filter Topology
open ReciprocityTheory.AnForm.A (Mollifier polyMax molli mollify_thm polyMax_le' polyMax_mono' le_polyMax
  limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular
noncomputable section
def regularisedAt {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}
    (R : RegChartData A) (ρ : Mollifier D) (η : Fin R.N → X → ℝ) (κ E t : ℝ) : X → ℝ :=
  R.regularised ρ (κ * Real.log (Real.log t⁻¹)) t
    (E * (Real.log (Real.log t⁻¹) / Real.log t⁻¹ + t)) η
def RegularisedMonotone.Statement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : ℕ) (A : FinHolAtlas D X)
    (R : RegChartData A) (ρ : Mollifier D) (η : Fin R.N → X → ℝ) (Cη κ E : ℝ),
    R.IsCutoffFamily η Cη → 0 ≤ κ → 0 ≤ E →
    ∃ C ℓ₀ : ℝ, ∀ t t₀ : ℝ, 0 < t → t ≤ t₀ → ℓ₀ ≤ Real.log t₀⁻¹ → ∀ x : X,
      regularisedAt R ρ η κ E t x ≤
        regularisedAt R ρ η κ E t₀ x + C * (Real.log (Real.log t₀⁻¹) / Real.log t₀⁻¹)
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


