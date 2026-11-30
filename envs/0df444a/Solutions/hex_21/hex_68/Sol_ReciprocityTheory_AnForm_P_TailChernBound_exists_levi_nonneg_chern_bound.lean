-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.TailChernBound.exists_levi_nonneg_chern_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:53:42.633695+00:00
-- url     : https://prove2.me/submissions/3af2ea5e-e973-4c0c-89a9-f067e759c465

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
import Theorems.hex_6b.hex_5c.Thm_ReciprocityTheory_AnForm_P_TailChernBound_chern_local
import Theorems.hex_15.hex_8a.Thm_ReciprocityTheory_AnForm_P_TailChernBound_levi_lin
import Theorems.hex_3e.hex_c6.Thm_ReciprocityTheory_AnForm_P_TailChernBound_base_change
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailChernBound
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace ReciprocityTheory.AnForm.P.TailChernBound
theorem _root_.solution [CompactSpace X] (A : FinHolAtlas e X) (Θ L : LocPot X)
    (hΘ : IsPotential A Θ) (hpos : IsPosPot A Θ) (hL : IsPotential A L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, (∀ a : ℝ, -|a| ≤ ε * a) → ∀ x k,
      ∀ y ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' (Θ.U x ∩ L.U x), ∀ v : Fin e → ℂ,
        0 ≤ levi ((fun z => C * Θ.φ x z + ε * L.φ x z) ∘ (A.chart k).symm) y v := by
  choose j hj using A.cover
  choose r hr m hsub hbd using fun p => chern_local A Θ L hΘ hpos hL p (j p) (hj p)
  have hVo : ∀ p, IsOpen ((A.chart (j p)).source ∩
      A.chart (j p) ⁻¹' Metric.ball (A.chart (j p) p) (r p)) := fun p =>
    (A.chart (j p)).continuousOn.isOpen_inter_preimage (A.chart (j p)).open_source
      Metric.isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (A.chart (j p)).source ∩ A.chart (j p) ⁻¹' Metric.ball (A.chart (j p) p) (r p))
    hVo (fun x _ => Set.mem_iUnion.2 ⟨x, hj x, Metric.mem_ball_self (hr x)⟩)
  obtain ⟨C, hC0, hCm⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ t, m i ≤ C :=
    ⟨∑ i ∈ t, |m i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i hi =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |m i|)
        (fun i _ => abs_nonneg _) hi)⟩
  refine ⟨C, hC0, ?_⟩
  intro ε hε x k y hy v
  have hU := ht (Set.mem_univ ((A.chart k).symm y))
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop] at hU
  obtain ⟨i, hit, hqi⟩ := hU
  have hq_src : (A.chart k).symm y ∈ (A.chart (j i)).source := hqi.1
  have hb_ball : A.chart (j i) ((A.chart k).symm y) ∈
      Metric.closedBall (A.chart (j i) i) (r i) := Metric.ball_subset_closedBall hqi.2
  have hb := hsub i hb_ball
  have hsb : (A.chart (j i)).symm (A.chart (j i) ((A.chart k).symm y)) = (A.chart k).symm y :=
    (A.chart (j i)).left_inv hq_src
  have hqΘi : (A.chart k).symm y ∈ Θ.U i := by
    have h : (A.chart (j i)).symm (A.chart (j i) ((A.chart k).symm y)) ∈ Θ.U i := hb.2.1
    rwa [hsb] at h
  have hqLi : (A.chart k).symm y ∈ L.U i := by
    have h : (A.chart (j i)).symm (A.chart (j i) ((A.chart k).symm y)) ∈ L.U i := hb.2.2
    rwa [hsb] at h
  have hqΘx : (A.chart k).symm y ∈ Θ.U x := hy.2.1
  have hqLx : (A.chart k).symm y ∈ L.U x := hy.2.2
  have hyT : y ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' (A.chart (j i)).source :=
    ⟨hy.1, hq_src⟩
  have hτ : AnalyticAt ℂ (A.chart (j i) ∘ (A.chart k).symm) y := A.holo k (j i) y hyT
  have hOT : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' (A.chart (j i)).source) :=
    (A.chart k).isOpen_inter_preimage_symm (A.chart (j i)).open_source
  have hchg : ∀ P : LocPot X, IsPotential A P → (A.chart k).symm y ∈ P.U x →
      levi (P.φ x ∘ (A.chart k).symm) y v =
        levi (P.φ x ∘ (A.chart (j i)).symm) (A.chart (j i) ((A.chart k).symm y))
          (fderiv ℂ (A.chart (j i) ∘ (A.chart k).symm) y v) := by
    intro P hP hqx
    have hev : (P.φ x ∘ (A.chart k).symm) =ᶠ[𝓝 y]
        (P.φ x ∘ (A.chart (j i)).symm) ∘ (A.chart (j i) ∘ (A.chart k).symm) := by
      filter_upwards [hOT.mem_nhds hyT] with z hz
      simp only [Function.comp_apply, (A.chart (j i)).left_inv hz.2]
    have hO : IsOpen ((A.chart (j i)).target ∩ (A.chart (j i)).symm ⁻¹' P.U x) :=
      (A.chart (j i)).isOpen_inter_preimage_symm (P.isOpen_U x)
    have hm : (A.chart (j i) ∘ (A.chart k).symm) y ∈
        (A.chart (j i)).target ∩ (A.chart (j i)).symm ⁻¹' P.U x :=
      ⟨(A.chart (j i)).map_source hq_src, by
        simp only [Set.mem_preimage, Function.comp_apply, hsb]; exact hqx⟩
    have hsm : ContDiffAt ℝ 2 (P.φ x ∘ (A.chart (j i)).symm)
        ((A.chart (j i) ∘ (A.chart k).symm) y) := by
      have h := (hP.1 x (j i)).contDiffAt (hO.mem_nhds hm)
      exact_mod_cast contDiffAt_infty.1 h 2
    exact (levi_congr hev v).trans (levi_comp v hτ hsm)
  have eΘ := (hchg Θ hΘ hqΘx).trans
    (base_change A Θ hΘ x i ((A.chart k).symm y) (j i) hq_src hqΘx hqΘi _)
  have eL := (hchg L hL hqLx).trans
    (base_change A L hL x i ((A.chart k).symm y) (j i) hq_src hqLx hqLi _)
  have hbd' := hbd i _ hb_ball (fderiv ℂ (A.chart (j i) ∘ (A.chart k).symm) y v)
  have hF0 : 0 ≤ levi (Θ.φ i ∘ (A.chart (j i)).symm) (A.chart (j i) ((A.chart k).symm y))
      (fderiv ℂ (A.chart (j i) ∘ (A.chart k).symm) y v) := by
    by_cases hw0 : fderiv ℂ (A.chart (j i) ∘ (A.chart k).symm) y v = 0
    · rw [hw0, levi_zero]
    · exact (hpos i (j i) _ ⟨hb.1, hb.2.1⟩ _ hw0).le
  have hFk : ContDiffAt ℝ 2 (Θ.φ x ∘ (A.chart k).symm) y := by
    have hO : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' Θ.U x) :=
      (A.chart k).isOpen_inter_preimage_symm (Θ.isOpen_U x)
    have h := (hΘ.1 x k).contDiffAt (hO.mem_nhds ⟨hy.1, hqΘx⟩)
    exact_mod_cast contDiffAt_infty.1 h 2
  have hLk : ContDiffAt ℝ 2 (L.φ x ∘ (A.chart k).symm) y := by
    have hO : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' L.U x) :=
      (A.chart k).isOpen_inter_preimage_symm (L.isOpen_U x)
    have h := (hL.1 x k).contDiffAt (hO.mem_nhds ⟨hy.1, hqLx⟩)
    exact_mod_cast contDiffAt_infty.1 h 2
  have hlin := levi_lin (z := y) C ε hFk hLk v
  refine le_of_le_of_eq ?_ hlin.symm
  rw [eΘ, eL]
  have h1 := hε (levi (L.φ i ∘ (A.chart (j i)).symm) (A.chart (j i) ((A.chart k).symm y))
      (fderiv ℂ (A.chart (j i) ∘ (A.chart k).symm) y v))
  have h2 := mul_le_mul_of_nonneg_right (hCm i hit) hF0
  linarith
end ReciprocityTheory.AnForm.P.TailChernBound
