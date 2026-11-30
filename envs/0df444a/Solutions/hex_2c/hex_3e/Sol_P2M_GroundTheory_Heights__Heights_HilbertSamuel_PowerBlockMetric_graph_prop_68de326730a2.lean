-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_graph_prop_68de326730a2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:54.913963+00:00
-- url     : https://prove2.me/submissions/bf3b41ef-6ba3-45d1-90c1-51b78e3813b2

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
import Theorems.hex_bc.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_metric_ne_1a0d05c077b6
import Theorems.hex_54.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_val_spec_1fae38710ee5
import Theorems.hex_6a.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_exists_val_ne_bd756ba4ff37
import Theorems.hex_c7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_oldPart_mem_c1411eec72d1
import Theorems.hex_61.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_new_cross_fe15217db7bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
theorem _root_.solution {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m N : ℕ} {v : Fin N → Ω}
    (hv : ∀ j, v j ∈ chartLat y A.a m) (hgen : KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v)
    {z : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v))) :
    ∃ c : ℂ, ∀ j, z ⟨none, j⟩ = c * val y A m (v j) (basePart₂ z) := by
  have hx := oldPart_mem hz
  obtain ⟨j₀, hj₀⟩ := exists_val_ne hv hgen hx
  choose gh hgh hne using fun j => exists_rep_at (hv j) hx
  refine ⟨z ⟨none, j₀⟩ / val y A m (v j₀) (basePart₂ z), fun j => ?_⟩
  have e := new_cross (hgh j) (hgh j₀) hz
  rw [val_spec (hv j) hx (hgh j), val_spec (hv j₀) hx (hgh j₀)] at e
  have hH := metric_ne (A := A) hx m
  rw [div_mul_eq_mul_div, eq_div_iff hj₀]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hne j) (hne j₀)) hH)
  linear_combination e
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
