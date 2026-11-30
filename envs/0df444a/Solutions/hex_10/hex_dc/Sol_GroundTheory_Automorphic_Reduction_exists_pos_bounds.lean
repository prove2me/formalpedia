-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.exists_pos_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:06.837505+00:00
-- url     : https://prove2.me/submissions/f8253141-d4cd-4e8d-bbfb-c7ea71ac8ddc

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsCompact C)
    {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ C, 0 < f x) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x ∈ C, m ≤ f x ∧ f x ≤ M := by
  rcases C.eq_empty_or_nonempty with he | hne
  · exact ⟨1, 1, one_pos, le_rfl, fun x hx => by rw [he] at hx; exact hx.elim⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne hf.continuousOn
  obtain ⟨x₁, hx₁, hmax⟩ := hC.exists_isMaxOn hne hf.continuousOn
  exact ⟨f x₀, f x₁, hpos x₀ hx₀, hmin hx₁, fun x hx => ⟨hmin hx, hmax hx⟩⟩
end GroundTheory.Automorphic.Reduction
