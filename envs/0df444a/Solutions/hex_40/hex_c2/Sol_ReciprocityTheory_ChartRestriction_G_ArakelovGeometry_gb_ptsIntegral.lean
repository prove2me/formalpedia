-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gb_ptsIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:59.582825+00:00
-- url     : https://prove2.me/submissions/7fc5df8d-75e6-4594-b399-782b1778f5dd

import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_55.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStB
import Theorems.hex_e9.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_ptsIntegralAt
import Theorems.hex_19.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_isGoodProj
import Theorems.hex_2b.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_logNorm_one
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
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
theorem _root_.solution (hInd : PtsIndepStatement) {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)}
    (hL : IsSmoothHerm (HermLine.ofCone m))
    (harith : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1))
    {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) (hFS : IsPullFS x e m) :
    ptsIntegral (ι := GlobalTheory κ) (coordIdeal ℤ x) (purePot m D) (fun _ => 1) = projDeg x e := by
  have hg : IsGoodProj (coordIdeal ℤ x) (gbPsi e) := gb_isGoodProj hfr
  have hex : ∃ Ψ : (((k : Unit) → GlobalTheory κ k) → ℂ) →ₗ[ℂ] (Fin (D + 1) → ℂ), IsGoodProj (coordIdeal ℤ x) Ψ :=
    ⟨gbPsi e, hg⟩
  have hSm : IsSmoothHerm (gbOne (κ := κ)) := contDiffOn_const
  have hSec : IsSectionOn (coordIdeal ℤ x) (gbOne (κ := κ)) 1 := by
    refine ⟨fun _ => 0, fun _ => rfl, ?_, ?_⟩
    · intro mm hm k
      rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
      subst hm
      simp
    · intro h
      exact RingHom.ker_ne_top _ ((Ideal.eq_top_iff_one _).2 h)
  have key := hInd Unit (GlobalTheory κ) (coordIdeal ℤ x) D hex.choose (gbPsi e) (fun _ => HermLine.ofCone m)
    (gbOne (κ := κ)) 1 harith hex.choose_spec hg (fun _ => hL) hSm hSec
  rw [gb_logNorm_one] at key
  unfold ptsIntegral
  rw [dif_pos hex]
  exact key.trans (gb_ptsIntegralAt hfr hFS)
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
