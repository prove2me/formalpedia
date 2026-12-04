-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gb_fibre_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:51:12.406778+00:00
-- url     : https://prove2.me/submissions/31846986-6cb6-4a3f-ae14-6a40db12fdd1

import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_55.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStB
import Theorems.hex_88.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gbPsi_segre
import Theorems.hex_69.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_segre_injective
import Theorems.hex_71.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_mcPts_eq
import Theorems.hex_09.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_fibre_eq
import Theorems.hex_5d.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_prFib_smul
import Theorems.hex_52.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_analytic_scaledCons
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_b4.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_smul_mem_pts_coord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory Filter Topology
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ} {Δ : MvPolynomial (Fin (D + 1)) ℂ}
    (hΔ : IsDiscr x e Δ) {c : ℂ} (hc : c ≠ 0) {y : Fin D → ℂ}
    (hy : eval (c • (Fin.cons 1 y : Fin (D + 1) → ℂ)) Δ ≠ 0) :
    (fibre (coordIdeal ℤ x) (gbPsi e) y).Finite ∧
      (fibre (coordIdeal ℤ x) (gbPsi e) y).ncard = projDeg x e ∧
      ∀ w ∈ fibre (coordIdeal ℤ x) (gbPsi e) y, ∃ γ, IsSheet (coordIdeal ℤ x) (gbPsi e) y w γ := by
  obtain ⟨hfin, hcard, hsec, -⟩ := hΔ.2 _ hy
  have hS : prFib x e (Fin.cons 1 y) =
      (fun z => c⁻¹ • z) '' prFib x e (c • (Fin.cons 1 y : Fin (D + 1) → ℂ)) := by
    rw [← gb_prFib_smul x e (c • (Fin.cons 1 y : Fin (D + 1) → ℂ)) (inv_ne_zero hc), smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hinj : Function.Injective (fun z : Ix κ → ℂ => segre (ι := GlobalTheory κ) (c⁻¹ • z)) :=
    fun a b hab => smul_right_injective _ (inv_ne_zero hc) (gb_segre_injective hab)
  have hF : fibre (coordIdeal ℤ x) (gbPsi e) y =
      (fun z => segre (ι := GlobalTheory κ) (c⁻¹ • z)) '' prFib x e (c • (Fin.cons 1 y : Fin (D + 1) → ℂ)) := by
    rw [gb_fibre_eq, hS, Set.image_image]
  refine ⟨?_, ?_, ?_⟩
  · rw [hF]
    exact hfin.image _
  · rw [hF, Set.ncard_image_of_injective _ hinj, hcard]
  · intro w hw
    rw [hF] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨U, Γ, hU, hWU, hΓ, hΓW, hΓU⟩ := hsec z hz
    refine ⟨fun y' => c⁻¹ • Γ (c • (Fin.cons 1 y' : Fin (D + 1) → ℂ)), ?_, ?_⟩
    · simp only [hΓW]
    · have hcont : Continuous (fun y' : Fin D → ℂ => c • (Fin.cons 1 y' : Fin (D + 1) → ℂ)) :=
        continuousOn_univ.1 (gb_analytic_scaledCons c).continuousOn
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hWU)] with y' hy'
      have hmem := hΓU _ hy'
      refine ⟨?_, ?_, ?_⟩
      · exact ((hΓ.differentiableAt (hU.mem_nhds hy')).comp y'
          ((gb_analytic_scaledCons c) y' (Set.mem_univ _)).differentiableAt).const_smul c⁻¹
      · rw [gb_mcPts_eq]
        exact smul_mem_pts_coord x hmem.1 (inv_ne_zero hc)
      · rw [gbPsi_segre]
        funext k
        simp [hmem.2 k, hc]
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
