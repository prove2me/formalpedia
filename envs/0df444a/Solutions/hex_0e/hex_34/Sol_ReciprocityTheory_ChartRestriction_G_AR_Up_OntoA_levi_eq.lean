-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA.levi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:35:23.726396+00:00
-- url     : https://prove2.me/submissions/b7e02e1d-1de3-4233-9c16-528bc2f26355

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Definitions.hex_68.hex_e9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_MeasurableSetImageOfIsLocalHomeomorph
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_7f.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfA
import Theorems.hex_5d.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoA_gch_source
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoA_gch_isChart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_06.hex_9b.Thm_ReciprocityTheory_L2DbarEstimates_wd_congr
import Theorems.hex_f9.hex_23.Thm_ReciprocityTheory_L2DbarEstimates_wdb_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
private theorem coe_symm_apply_of_isChart_val {e : OpenPartialHomeomorph U (V n)}
    (he : IsChart n (Subtype.val : U → V n) e) {y : V n} (hy : y ∈ e.target) :
    ((e.symm y : U) : V n) = y := by
  rw [he (e.map_target hy)]
  exact e.right_inv hy
private theorem comp_chart_symm_eventuallyEq_of_mem_source {e : OpenPartialHomeomorph U (V n)}
    (he : IsChart n (Subtype.val : U → V n) e) {x : U} (hx : x ∈ e.source) (g : V n → ℂ) :
    ((fun y : U => g y.1) ∘ e.symm) =ᶠ[𝓝 x.1] g := by
  have hxt : (x : V n) ∈ e.target := by
    rw [he hx]
    exact e.map_source hx
  filter_upwards [e.open_target.mem_nhds hxt] with y hy
  simp only [Function.comp_apply, coe_symm_apply_of_isChart_val he hy]
private theorem db_val_eq_wdb_of_isOpen (hU : IsOpen U) [Nonempty U] (j : Fin n) (G : V n → ℂ) (x : U) :
    db n (Subtype.val : U → V n) j (fun y => G y.1) x = wdb n j G x.1 := by
  have h : ∃ e : OpenPartialHomeomorph U (V n), IsChart n (Subtype.val : U → V n) e ∧
      x ∈ e.source := ⟨gch hU, gch_isChart hU, by rw [gch_source]; trivial⟩
  unfold db
  rw [dif_pos h]
  exact wdb_congr (comp_chart_symm_eventuallyEq_of_mem_source (Classical.choose_spec h).1 (Classical.choose_spec h).2 G)
private theorem d_val_eq_wd_of_isOpen (hU : IsOpen U) [Nonempty U] (j : Fin n) (G : V n → ℂ) (x : U) :
    d n (Subtype.val : U → V n) j (fun y => G y.1) x = wd n j G x.1 := by
  have h : ∃ e : OpenPartialHomeomorph U (V n), IsChart n (Subtype.val : U → V n) e ∧
      x ∈ e.source := ⟨gch hU, gch_isChart hU, by rw [gch_source]; trivial⟩
  unfold d
  rw [dif_pos h]
  exact wd_congr (comp_chart_symm_eventuallyEq_of_mem_source (Classical.choose_spec h).1 (Classical.choose_spec h).2 G)
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA
theorem _root_.solution (hU : IsOpen U) [Nonempty U] (ph : V n → ℝ) (x : U) (ξ : Fin n → ℂ) :
    Levi n (Subtype.val : U → V n) (fun y => ph y.1) x ξ =
      leviV n (fun w => (ph w : ℂ)) x.1 ξ := by
  have hin : ∀ k, db n (Subtype.val : U → V n) k (fun y => ((ph y.1 : ℝ) : ℂ)) =
      fun y => wdb n k (fun w => (ph w : ℂ)) y.1 :=
    fun k => funext fun y => db_val_eq_wdb_of_isOpen hU k (fun w => (ph w : ℂ)) y
  unfold Levi leviV
  simp only [hin, d_val_eq_wd_of_isOpen hU]
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA
