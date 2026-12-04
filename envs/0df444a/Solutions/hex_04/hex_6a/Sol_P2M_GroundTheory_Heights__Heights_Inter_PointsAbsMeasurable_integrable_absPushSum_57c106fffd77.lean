-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_integrable_absPushSum_57c106fffd77
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:48.961372+00:00
-- url     : https://prove2.me/submissions/b05ed9d9-52ef-4fe4-bf38-b1edfb5faa19

import Mathlib
import Definitions.hex_21.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsAbsMeasurable
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
import Definitions.hex_4a.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAbsMeasurable
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_59.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_Geo_area_open
import Theorems.hex_61.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fib_term
import Theorems.hex_c4.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_goodT_fibre_eq
import Theorems.hex_15.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_integrableOn_chart
import Theorems.hex_65.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isOpen_goodT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory Set Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.Inter.PointsAbsMeasurable
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.Inter.PointsAbsMeasurable
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (q : X → Fin e → ℂ) (S : Set X)
    (hS : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S) = 0)
    (hq : ∀ x ∉ S, ∀ j, x ∈ (A.chart j).source →
      AnalyticAt ℂ (q ∘ (A.chart j).symm) (A.chart j x) ∧
        LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) (A.chart j x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0)
    (hfin : ∀ y, (q ⁻¹' {y} \ S).Finite) (g : X → ℝ) (hg : MIntegrable A Φ g) :
    Integrable (fun y => ∑ᶠ x ∈ q ⁻¹' {y} \ S, |g x * pushDens A Φ q x|) := by
  classical
  have hne : Nonempty (ChartPartition A) := existsPartition A
  set Pt := hne.some with hPt
  set hj : Fin A.n → (Fin e → ℂ) → ℝ := fun j u =>
    |Pt.χ j ((A.chart j).symm u) * g ((A.chart j).symm u) * locDens A Φ j u| with hhj
  set Qj : Fin A.n → (Fin e → ℂ) → (Fin e → ℂ) := fun j => q ∘ (A.chart j).symm with hQj
  set N : Fin A.n → Set (Fin e → ℂ) :=
    fun j => Qj j '' (goodT A q j ∩ (A.chart j).symm ⁻¹' S) with hNdef
  have hN : ∀ j, volume (N j) = 0 := by
    intro j
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ ?_
    · intro u hu
      exact (hu.1.2.1.differentiableAt.restrictScalars ℝ).differentiableWithinAt
    · exact measure_mono_null (inter_subset_inter_left _ fun u (hu : u ∈ goodT A q j) => hu.1) (hS j)
  have hfib : ∀ j, ∀ y ∉ N j, goodT A q j ∩ Qj j ⁻¹' {y} =
      (A.chart j) '' ((A.chart j).source ∩ (q ⁻¹' {y} \ S)) :=
    fun j y hy => goodT_fibre_eq A q S hq j hy
  have hfinj : ∀ j, ∀ᵐ y, (goodT A q j ∩ Qj j ⁻¹' {y}).Finite := by
    intro j
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hN j)] with y hy
    rw [hfib j y hy]
    exact ((hfin y).subset inter_subset_right).image _
  have hint : ∀ j, Integrable (fibSum (goodT A q j) (Qj j) (hj j)) := fun j =>
    (area_open (isOpen_goodT A q j) (fun u hu => hu.2)
      ((show IntegrableOn (hj j) (A.chart j).target volume from
        (integrableOn_chart A Pt Φ g hg j).abs).mono_set fun u hu => hu.1) (hfinj j)).1
  refine (integrable_finsetSum Finset.univ fun j _ => hint j).congr ?_
  have hNall : ∀ᵐ y, ∀ j, y ∉ N j :=
    ae_all_iff.mpr fun j => measure_eq_zero_iff_ae_notMem.mp (hN j)
  filter_upwards [hNall] with y hy
  have hterm : ∀ j, fibSum (goodT A q j) (Qj j) (hj j) y =
      ∑ᶠ x ∈ q ⁻¹' {y} \ S, Pt.χ j x * |g x * pushDens A Φ q x| := by
    intro j
    unfold fibSum
    rw [hfib j y (hy j), finsum_mem_image ((A.chart j).injOn.mono inter_subset_left)]
    refine (finsum_mem_congr (g := fun x => Pt.χ j x * |g x * pushDens A Φ q x|) rfl
      fun x hx => ?_).trans ?_
    · have hJ : 0 ≤ jacN (Qj j) (A.chart j x) := by unfold jacN; positivity
      calc hj j (A.chart j x) / jacN (Qj j) (A.chart j x)
          = |Pt.χ j ((A.chart j).symm (A.chart j x)) * g ((A.chart j).symm (A.chart j x)) *
              locDens A Φ j (A.chart j x) / jacN (Qj j) (A.chart j x)| := by
            rw [abs_div, abs_of_nonneg hJ]
        _ = |Pt.χ j x * (g x * pushDens A Φ q x)| := by
            rw [fib_term A Φ hΦ q S hq Pt g j hx.1 hx.2.2]
        _ = Pt.χ j x * |g x * pushDens A Φ q x| := by
            rw [abs_mul, abs_of_nonneg (Pt.nonneg j x)]
    · refine finsum_mem_inter_support_eq' _ _ _ fun x hx => ?_
      have hχ : Pt.χ j x ≠ 0 := left_ne_zero_of_mul hx
      have hxs : x ∈ (A.chart j).source := Pt.tsupport_subset j (subset_tsupport _ hχ)
      exact ⟨fun h => h.2, fun h => ⟨hxs, h⟩⟩
  simp_rw [hterm]
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin y)]
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ (hfin y)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, Pt.sum_eq_one x, one_mul]
end GroundTheory.Heights₂.Heights.Inter.PointsAbsMeasurable
