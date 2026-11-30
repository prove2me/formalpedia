-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_mul_monomial_mem_a45e68cc94e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:41:49.491986+00:00
-- url     : https://prove2.me/submissions/7134e42f-ef7e-4eb4-84c8-61841d5322b9

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
import Theorems.hex_1d.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_chartLat_mul_18b8e6f02236
import Theorems.hex_56.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_prod_pow_mem_chartLat_113a099839a4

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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
theorem _root_.solution {y : (Σ k, ι k) → Ω} {a : K → ℤ} {q : ℕ} {w : Fin q → Ω} {n : ℕ} {s : Ω}
    (hs : s ∈ chartLat y a n) (hw : ∀ j, w j ∈ chartLat y a 1) (μ : Fin q → ℕ) :
    s * ∏ j, w j ^ μ j ∈ chartLat y a (n + ∑ j, μ j) := by
  have h := prod_pow_mem_chartLat (y := y) (a := a) Finset.univ w μ 1 (fun j _ _ => hw j)
  rw [one_mul] at h
  exact chartLat_mul hs h
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
