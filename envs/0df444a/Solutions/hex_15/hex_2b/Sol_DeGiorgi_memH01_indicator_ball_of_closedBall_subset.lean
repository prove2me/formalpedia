-- Prove2me | solution 1 for DeGiorgi.memH01_indicator_ball_of_closedBall_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:18:22.593193+00:00
-- url     : https://prove2.me/submissions/28a9fbaa-1e41-45cd-945d-ea3eefeecca9

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_98.hex_20.Thm_DeGiorgi_memW01p_of_memW1p_of_tsupport_subset
import Theorems.hex_61.hex_9f.Thm_DeGiorgi_zeroExtend_memW01p_p
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace EllipticCoeff
end EllipticCoeff
namespace NormalizedEllipticCoeff
end NormalizedEllipticCoeff
omit [NeZero d] in
private lemma ball_indicator_support_subset_closedBall
    {c : E} {r : ℝ} {φ : E → ℝ} :
    Function.support ((Metric.ball c r).indicator φ) ⊆ Metric.closedBall c r := by
  intro x hx
  by_contra hx_closed
  have hxball : x ∉ Metric.ball c r := by
    intro hxball
    exact hx_closed (Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hxball)))
  have hzero : (Metric.ball c r).indicator φ x = 0 := by
    simp [hxball]
  exact hx hzero
omit [NeZero d] in
private lemma ball_indicator_tsupport_subset_closedBall
    {c : E} {r : ℝ} {φ : E → ℝ} :
    tsupport ((Metric.ball c r).indicator φ) ⊆ Metric.closedBall c r := by
  calc
    tsupport ((Metric.ball c r).indicator φ)
        ⊆ closure (Function.support ((Metric.ball c r).indicator φ)) := by
          simp [tsupport]
    _ ⊆ closure (Metric.closedBall c r) := by
          exact closure_mono
            (ball_indicator_support_subset_closedBall (c := c) (r := r) (φ := φ))
    _ = Metric.closedBall c r := by
          rw [(Metric.isClosed_closedBall : IsClosed (Metric.closedBall c r)).closure_eq]
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (_hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ Ω)
    {φ : E → ℝ} (hφ0 : MemH01 φ (Metric.ball c r)) :
    MemH01 ((Metric.ball c r).indicator φ) Ω := by
  let hφ0_real : MemW01p (ENNReal.ofReal (2 : ℝ)) φ (Metric.ball c r) := by
    simpa using hφ0
  have hball0 : MemW01p 2 ((Metric.ball c r).indicator φ) Set.univ := by
    simpa using
      (zeroExtend_memW01p_p (d := d) Metric.isOpen_ball
        (p := 2) (by norm_num : (1 : ℝ) < 2) hφ0_real)
  let hballw : MemW1pWitness 2 ((Metric.ball c r).indicator φ) Set.univ :=
    MemW1p.someWitness (MemW01p.memW1p hball0)
  have hball_memW1p_Ω :
      MemW1p (ENNReal.ofReal (2 : ℝ)) ((Metric.ball c r).indicator φ) Ω := by
    simpa using (hballw.restrict hΩ (by intro x hx; simp)).memW1p
  have hcompact :
      HasCompactSupport ((Metric.ball c r).indicator φ) := by
    refine HasCompactSupport.intro'
      (isCompact_closedBall c r) Metric.isClosed_closedBall ?_
    intro x hx
    have hxball : x ∉ Metric.ball c r := by
      intro hxball
      exact hx (Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hxball)))
    simp [hxball]
  have htsub : tsupport ((Metric.ball c r).indicator φ) ⊆ Ω := by
    exact (ball_indicator_tsupport_subset_closedBall (c := c) (r := r) (φ := φ)).trans hsub
  simpa using
    (memW01p_of_memW1p_of_tsupport_subset
      (d := d) hΩ (by norm_num : (1 : ℝ) < 2) hball_memW1p_Ω hcompact htsub)
end DeGiorgi
