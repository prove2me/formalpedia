-- Prove2me | solution 1 for FiniteEnergyPlane.diskJet1_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:52:08.879884+00:00
-- url     : https://prove2.me/submissions/bc3438c9-9c1f-49d3-8b79-7042550b53e5

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

open MeasureTheory Metric FiniteEnergyPlane Topology
open scoped ContDiff ENNReal

theorem solution (f g : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hg : ContDiffOn ℝ ∞ g (closedBall 0 1)) (a b : ℝ) :
    diskJet1 (a • f + b • g) = a • diskJet1 f + b • diskJet1 g := by
  have huniq : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
      ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (by simp)⟩
  haveI : IsFiniteMeasure diskMeasure := ⟨by
    rw [diskMeasure, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  -- A function continuous on the closed disk is in `L⁴` of the open disk.
  have memLp_of_continuousOn : ∀ {φ : ℂ → V 1}, ContinuousOn φ (closedBall 0 1) →
      MemLp φ 4 diskMeasure := by
    intro φ hφ
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hφ
    refine MemLp.of_bound ?_ C ?_
    · exact hφ.aestronglyMeasurable_of_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
        measurableSet_ball ball_subset_closedBall
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hC x (ball_subset_closedBall hx)
  have hfmem : MemLp f 4 diskMeasure := memLp_of_continuousOn hf.continuousOn
  have hgmem : MemLp g 4 diskMeasure := memLp_of_continuousOn hg.continuousOn
  -- The first derivative of a map smooth on the closed disk is in `L⁴` of the open disk:
  -- on the open disk it agrees with `fderivWithin` on the closed disk, which is continuous
  -- on the closed disk and hence bounded there.
  have memLp_iter : ∀ {u : ℂ → V 1}, ContDiffOn ℝ ∞ u (closedBall 0 1) →
      MemLp (iteratedFDeriv ℝ 1 u) 4 diskMeasure := by
    intro u hu
    have hcontW : ContinuousOn (fderivWithin ℝ u (closedBall 0 1)) (closedBall 0 1) :=
      hu.continuousOn_fderivWithin huniq (by simp)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcontW
    have haesm : AEStronglyMeasurable (iteratedFDeriv ℝ 1 u) diskMeasure := by
      have hcont : ContinuousOn
          ((continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm ∘
            fderivWithin ℝ u (closedBall 0 1)) (closedBall 0 1) :=
        ((continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm.continuous).comp_continuousOn hcontW
      refine (hcont.aestronglyMeasurable_of_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
        measurableSet_ball ball_subset_closedBall).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 x :=
        mem_nhds_iff.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, hx⟩
      ext m
      simp only [Function.comp_apply, iteratedFDeriv_one_apply, ← fderivWithin_of_mem_nhds hnhds]
      rfl
    refine MemLp.of_bound haesm C ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, hx⟩
    rw [norm_iteratedFDeriv_one, ← fderivWithin_of_mem_nhds hnhds]
    exact hC x (ball_subset_closedBall hx)
  have hf1 : MemLp (iteratedFDeriv ℝ 1 f) 4 diskMeasure := memLp_iter hf
  have hg1 : MemLp (iteratedFDeriv ℝ 1 g) 4 diskMeasure := memLp_iter hg
  have hfgmem : MemLp (a • f + b • g) 4 diskMeasure :=
    (hfmem.const_smul a).add (hgmem.const_smul b)
  have hfg1mem : MemLp (iteratedFDeriv ℝ 1 (a • f + b • g)) 4 diskMeasure :=
    memLp_iter ((hf.const_smul a).add (hg.const_smul b))
  have toLp_eq : ∀ {X : Type} [NormedAddCommGroup X] {φ : ℂ → X}
      (hφ : MemLp φ 4 diskMeasure), diskLpOrZero φ = hφ.toLp φ := by
    intro X _ φ hφ
    simp only [diskLpOrZero, dif_pos hφ]
  -- The derivative is linear on the open disk, by linearity of `fderiv`.
  have hae : iteratedFDeriv ℝ 1 (a • f + b • g) =ᵐ[diskMeasure]
      (a • iteratedFDeriv ℝ 1 f + b • iteratedFDeriv ℝ 1 g) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, hx⟩
    have hfAt : HasFDerivAt f (fderiv ℝ f x) x :=
      ((hf.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
    have hgAt : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hg.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
    have hder := ((hfAt.const_smul a).add (hgAt.const_smul b)).fderiv
    ext m
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousMultilinearMap.add_apply,
      ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply]
    rw [hder]
    simp
  have hcomp1 : diskLpOrZero (a • f + b • g) =
      a • diskLpOrZero f + b • diskLpOrZero g := by
    rw [toLp_eq hfgmem, toLp_eq hfmem, toLp_eq hgmem]
    exact (MemLp.toLp_add (hfmem.const_smul a) (hgmem.const_smul b)).trans
      (by rw [MemLp.toLp_const_smul, MemLp.toLp_const_smul])
  have hcomp2 : diskLpOrZero (iteratedFDeriv ℝ 1 (a • f + b • g)) =
      a • diskLpOrZero (iteratedFDeriv ℝ 1 f) + b • diskLpOrZero (iteratedFDeriv ℝ 1 g) := by
    rw [toLp_eq hfg1mem, toLp_eq hf1, toLp_eq hg1]
    refine (MemLp.toLp_congr hfg1mem ((hf1.const_smul a).add (hg1.const_smul b)) hae).trans ?_
    exact (MemLp.toLp_add (hf1.const_smul a) (hg1.const_smul b)).trans
      (congrArg₂ (· + ·) (MemLp.toLp_const_smul a hf1) (MemLp.toLp_const_smul b hg1))
  refine Prod.ext ?_ ?_ <;>
    simp only [diskJet1, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  · exact hcomp1
  · exact hcomp2
