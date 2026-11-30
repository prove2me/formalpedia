-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.TailChernBound.base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:00.398129+00:00
-- url     : https://prove2.me/submissions/d28acee5-ac6d-41ac-be46-4132730825bc

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Theorems.hex_15.hex_8a.Thm_ReciprocityTheory_AnForm_P_TailChernBound_levi_lin
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailChernBound
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace ReciprocityTheory.AnForm.P.TailChernBound
theorem _root_.solution (A : FinHolAtlas e X) (P : LocPot X) (hP : IsPotential A P) (x p q : X)
    (j : Fin A.n) (hqs : q ∈ (A.chart j).source) (hqx : q ∈ P.U x) (hqp : q ∈ P.U p)
    (u : Fin e → ℂ) :
    levi (P.φ x ∘ (A.chart j).symm) (A.chart j q) u =
      levi (P.φ p ∘ (A.chart j).symm) (A.chart j q) u := by
  obtain ⟨W, hWo, hqW, G, hG, hGeq⟩ := hP.2 x p q ⟨hqx, hqp⟩
  have ha_t : A.chart j q ∈ (A.chart j).target := (A.chart j).map_source hqs
  have hsa : (A.chart j).symm (A.chart j q) = q := (A.chart j).left_inv hqs
  have hSo : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (W ∩ P.U x ∩ P.U p)) :=
    (A.chart j).isOpen_inter_preimage_symm ((hWo.inter (P.isOpen_U x)).inter (P.isOpen_U p))
  have haS : A.chart j q ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (W ∩ P.U x ∩ P.U p) :=
    ⟨ha_t, by rw [Set.mem_preimage, hsa]; exact ⟨⟨hqW, hqx⟩, hqp⟩⟩
  have hev : (P.φ x ∘ (A.chart j).symm) =ᶠ[𝓝 (A.chart j q)]
      fun y => 1 * (P.φ p ∘ (A.chart j).symm) y + 1 * ((G ∘ (A.chart j).symm) y).re := by
    filter_upwards [hSo.mem_nhds haS] with y hy
    have h1 := hGeq ((A.chart j).symm y) hy.2
    simp only [Function.comp_apply]
    linarith
  have hpo : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' P.U p) :=
    (A.chart j).isOpen_inter_preimage_symm (P.isOpen_U p)
  have hpa : A.chart j q ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' P.U p :=
    ⟨ha_t, by rw [Set.mem_preimage, hsa]; exact hqp⟩
  have hsx : ContDiffAt ℝ 2 (P.φ p ∘ (A.chart j).symm) (A.chart j q) := by
    have h := (hP.1 p j).contDiffAt (hpo.mem_nhds hpa)
    exact_mod_cast contDiffAt_infty.1 h 2
  have hGa : AnalyticAt ℂ (G ∘ (A.chart j).symm) (A.chart j q) :=
    hG j (A.chart j q) ⟨ha_t, by rw [Set.mem_preimage, hsa]; exact hqW⟩
  have hre : ContDiffAt ℝ 2 (fun y => ((G ∘ (A.chart j).symm) y).re) (A.chart j q) :=
    Complex.reCLM.contDiff.contDiffAt.comp (A.chart j q)
      ((hGa.contDiffAt (n := 2)).restrict_scalars ℝ)
  have h2 := levi_lin (z := A.chart j q) (1 : ℝ) 1 hsx hre u
  rw [levi_congr hev u, h2, levi_re_analytic hGa u]
  ring
end ReciprocityTheory.AnForm.P.TailChernBound
