-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_thGe_pullback_8f8f663f6bbe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:14.418668+00:00
-- url     : https://prove2.me/submissions/16d6cce9-6dda-402b-9d9f-6e0cfc241754

import Mathlib
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_e6.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Pullback
import Theorems.hex_f0.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_contDiffAt_comp_map_c468200cb4ec
import Theorems.hex_d3.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_comp_map_01b957a641a3
import Theorems.hex_cf.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_compat_chart_63c19b4cc322
import Theorems.hex_6e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_contDiffAt_comp_symm_0d25af8a761a
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_zero levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential HoloMap IsDegreeOff mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ThGe ell errE)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.ChartLeviThGe (compat_chart contDiffAt_comp_symm)
noncomputable section
variable {D E : ℕ} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  {B : FinHolAtlas D Y} {A : FinHolAtlas E Z} {f : Y → Z}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {R' : RegChartData B} {R : RegChartData A} (hP : IsPullbackData R' R f)
    {K : ℝ} (hK : ∀ (x x' : Y) (k : Fin B.n),
      ∀ y ∈ (B.chart k).target ∩ (B.chart k).symm ⁻¹' (R'.om.U x ∩ f ⁻¹' R.om.U (f x')),
      ∀ w : Fin D → ℂ, levi ((fun z => R.om.φ (f x') (f z)) ∘ (B.chart k).symm) y w ≤
        K * levi (R'.om.φ x ∘ (B.chart k).symm) y w)
    {g : Z → ℝ} (hg : A.Smooth g) {e e' : ℝ} (hS : ThGe A R.θ g R.om (-e))
    (he : |e| * |K| ≤ e') : ThGe B R'.θ (g ∘ f) R'.om (-e') := by
  intro x k y hy w
  have hyt : y ∈ (B.chart k).target := hy.1
  have hqs : (B.chart k).symm y ∈ (B.chart k).source := (B.chart k).map_target hyt
  have hqy : B.chart k ((B.chart k).symm y) = y := (B.chart k).right_inv hyt
  obtain ⟨k', hk'⟩ := A.cover (f ((B.chart k).symm y))
  have hp' : A.chart k' (f ((B.chart k).symm y)) ∈ (A.chart k').target :=
    (A.chart k').map_source hk'
  have hpp : (A.chart k').symm (A.chart k' (f ((B.chart k).symm y))) = f ((B.chart k).symm y) :=
    (A.chart k').left_inv hk'
  have hθ' : ContDiffAt ℝ 2 (R'.θ.φ x ∘ (B.chart k).symm) y := by
    have h := contDiffAt_comp_symm (R'.θ.isOpen_U x) (R'.θ_pot.1 x) (compat_chart B k) hy.2.1 hqs
    rwa [hqy] at h
  have hgC := contDiffAt_comp_symm isOpen_univ hg (compat_chart A k') trivial hk'
  have hθC := contDiffAt_comp_symm (R.θ.isOpen_U (f ((B.chart k).symm y)))
    (R.θ_pot.1 (f ((B.chart k).symm y))) (compat_chart A k') (R.θ.mem_U _) hk'
  have hωC := contDiffAt_comp_symm (R.om.isOpen_U (f ((B.chart k).symm y)))
    (R.om_pot.1 (f ((B.chart k).symm y))) (compat_chart A k') (R.om.mem_U _) hk'
  have hsumC : ContDiffAt ℝ 2
      ((fun z => R.θ.φ (f ((B.chart k).symm y)) z + g z) ∘ (A.chart k').symm)
      (A.chart k' (f ((B.chart k).symm y))) := hθC.add hgC

  have e1 : levi ((fun z => R'.θ.φ x z + (g ∘ f) z) ∘ (B.chart k).symm) y w =
      levi (R'.θ.φ x ∘ (B.chart k).symm) y w + 1 * levi ((g ∘ f) ∘ (B.chart k).symm) y w := by
    rw [← levi_add_smul 1 hθ' (contDiffAt_comp_map hP.holo g k k' hyt hk' hgC) w]
    exact levi_congr (Eventually.of_forall fun z => by simp [Function.comp]) w
  have e2 : levi (((fun z => R.θ.φ (f ((B.chart k).symm y)) z + g z) ∘ f) ∘ (B.chart k).symm) y w =
      levi ((R.θ.φ (f ((B.chart k).symm y)) ∘ f) ∘ (B.chart k).symm) y w +
        1 * levi ((g ∘ f) ∘ (B.chart k).symm) y w := by
    rw [← levi_add_smul 1 (contDiffAt_comp_map hP.holo _ k k' hyt hk' hθC)
      (contDiffAt_comp_map hP.holo g k k' hyt hk' hgC) w]
    exact levi_congr (Eventually.of_forall fun z => by simp [Function.comp]) w
  have e3 := levi_comp_map hP.holo _ k k' hyt hk' hsumC w
  have e4 : levi (R'.θ.φ x ∘ (B.chart k).symm) y w =
      levi ((R.θ.φ (f ((B.chart k).symm y)) ∘ f) ∘ (B.chart k).symm) y w :=
    hP.θ_eq x ((B.chart k).symm y) k y ⟨hyt, hy.2.1, R.θ.mem_U _⟩ w
  have hbase := hS (f ((B.chart k).symm y)) k' (A.chart k' (f ((B.chart k).symm y)))
    ⟨hp', by rw [Set.mem_preimage, hpp]; exact ⟨R.θ.mem_U _, R.om.mem_U _⟩⟩
    (fderiv ℂ (A.chart k' ∘ f ∘ (B.chart k).symm) y w)
  have e5 := levi_comp_map hP.holo _ k k' hyt hk' hωC w
  have hKy := hK x ((B.chart k).symm y) k y ⟨hyt, hy.2.2, R.om.mem_U _⟩ w
  have hLz : 0 ≤ levi (R.om.φ (f ((B.chart k).symm y)) ∘ (A.chart k').symm)
      (A.chart k' (f ((B.chart k).symm y))) (fderiv ℂ (A.chart k' ∘ f ∘ (B.chart k).symm) y w) := by
    by_cases hv : fderiv ℂ (A.chart k' ∘ f ∘ (B.chart k).symm) y w = 0
    · rw [hv, levi_zero]
    · exact (R.om_pos _ k' _ ⟨hp', by rw [Set.mem_preimage, hpp]; exact R.om.mem_U _⟩ _ hv).le
  have hL' : 0 ≤ levi (R'.om.φ x ∘ (B.chart k).symm) y w := by
    by_cases hw : w = 0
    · rw [hw, levi_zero]
    · exact (R'.om_pos x k y ⟨hyt, hy.2.2⟩ w hw).le
  have hz : levi ((fun z => R.om.φ (f ((B.chart k).symm y)) (f z)) ∘ (B.chart k).symm) y w =
      levi (R.om.φ (f ((B.chart k).symm y)) ∘ (A.chart k').symm)
        (A.chart k' (f ((B.chart k).symm y))) (fderiv ℂ (A.chart k' ∘ f ∘ (B.chart k).symm) y w) :=
    e5
  rw [hz] at hKy
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self e) hLz
  have h2 := mul_le_mul_of_nonneg_left (hKy.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hL'))
    (abs_nonneg e)
  have h3 := mul_le_mul_of_nonneg_right he hL'
  rw [e1, e4, ← e2, e3]
  nlinarith
end GroundTheory.Heights₂.Heights.AnalyticLimit
