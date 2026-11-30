-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.not_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:57:38.205047+00:00
-- url     : https://prove2.me/submissions/57a0b297-3c5a-4a6a-99f4-ffc758cdef51

import Definitions.hex_a4.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeE
import Definitions.hex_16.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeK
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Theorems.hex_7a.hex_36.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_brFib_finite__eaaf1fca3d82
import Theorems.hex_bb.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isOpen_chart_notB
import Theorems.hex_c6.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_infinite_fibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter Set
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ} (R : AnLogRes P J e)
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (j : Fin R.A.n) {O : Set (Fin e → ℂ)}
    (hO : IsOpen O) (hOt : O ⊆ (R.A.chart j).target) (hne : O.Nonempty)
    (h0 : ∀ u ∈ O, Ψ (segre (R.lift ((R.A.chart j).symm u) ((R.A.chart j).symm u))) 0 ≠ 0)
    (han : AnalyticOnNhd ℂ (brQ R Ψ ∘ (R.A.chart j).symm) O)
    (hdet : ∀ u ∈ O, LinearMap.det (fderiv ℂ (brQ R Ψ ∘ (R.A.chart j).symm) u :
      (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) = 0) : False := by

  set O' := O ∩ ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' {x | R.lift x x ∉ mcPts J})
  have hO' : IsOpen O' := hO.inter (isOpen_chart_notB R j)
  have hO'ne : O'.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have hsub : O ⊆ (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' {x | R.lift x x ∈ mcPts J} := by
      intro u hu
      refine ⟨hOt hu, ?_⟩
      by_contra hb
      have hu' : u ∈ O' := ⟨hu, hOt hu, hb⟩
      rw [hcon] at hu'
      exact hu'
    exact (hO.measure_pos volume hne).ne' (measure_mono_null hsub (R.null j))

  obtain ⟨y, hy⟩ := exists_infinite_fibre hO' hO'ne (han.mono Set.inter_subset_left)
    (fun u hu => hdet u hu.1)
  apply hy
  refine Set.Finite.of_finite_image (f := (R.A.chart j).symm) ?_
    ((R.A.chart j).symm.injOn.mono fun u hu => hu.1.2.1)
  refine (brFib_finite' R Ψ hP hΨ y).subset ?_
  rintro _ ⟨u, ⟨huO', huy⟩, rfl⟩
  exact ⟨huy, huO'.2.2, h0 u huO'.1⟩
end ReciprocityTheory.ChartRestriction.G.Geo
