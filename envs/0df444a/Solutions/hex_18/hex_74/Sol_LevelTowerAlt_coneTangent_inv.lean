-- Prove2me | solution 1 for LevelTowerAlt.coneTangent_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:08.464482+00:00
-- url     : https://prove2.me/submissions/b8956e86-12bb-4a8b-bbb2-5c7500af724b

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_b6.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChart
import Definitions.hex_41.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChartStatement
import Definitions.hex_83.hex_88.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtLogH
import Definitions.hex_e0.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviNonnegSemipositiveLine
import Theorems.hex_17.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_eval_pderiv_scale
import Theorems.hex_b6.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_mem_tanIdeal
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)}
open MvPolynomial
namespace LevelTowerAlt
theorem _root_.solution (hP : IsMultiHomogIdeal P) {z w : (Σ k, J k) → ℂ} (hz : z ∈ mcPts P) {c : K → ℂ}
    (hc : ∀ k, c k ≠ 0) (hw : IsConeTangent (Int.castRingHom ℂ) P (torusSmul c z) w) :
    IsConeTangent (Int.castRingHom ℂ) P z (torusSmul c⁻¹ w) := by
  obtain ⟨S, hS, hPS⟩ := hP
  have hle : Ideal.span S ≤ (tanIdeal z (torusSmul c⁻¹ w)).comap (MvPolynomial.map (Int.castRingHom ℂ)) := by
    rw [Ideal.span_le]
    intro f hf
    obtain ⟨d, hd⟩ := hS f hf
    have hfP : f ∈ P := by rw [hPS]; exact Ideal.subset_span hf
    refine mem_tanIdeal.2 ⟨hz.2 f hfP, ?_⟩
    have hd' : ReciprocityTheory.AnForm.R.IsMultiHomog (MvPolynomial.map (Int.castRingHom ℂ) f) d :=
      fun m hm k => hd m (support_map_subset _ _ hm) k
    have hne : (∏ k, c k ^ d k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)
    apply mul_left_cancel₀ hne
    rw [mul_zero, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hw f hfP)
    rw [← _root_.mul_assoc, ← eval_pderiv_scale hd' c z q]
    have := hc q.1
    show c q.1 * eval (torusSmul c z) (pderiv q (MvPolynomial.map (Int.castRingHom ℂ) f)) * ((c q.1)⁻¹ * w q) = _
    field_simp
  intro f hf
  rw [hPS] at hf
  exact (mem_tanIdeal.1 (hle hf)).2
end LevelTowerAlt
