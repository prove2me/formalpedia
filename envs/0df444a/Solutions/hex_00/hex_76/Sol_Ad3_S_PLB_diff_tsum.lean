-- Prove2me | solution 1 for Ad3.S.PLB.diff_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:50.638485+00:00
-- url     : https://prove2.me/submissions/1df9e3d6-07ab-43bc-9ea2-8a7eb78a4383

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
import Theorems.hex_be.hex_ce.Thm_Ad3_S_PLB_sumr
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
open Ad3 Ad3.S
open Ad3.S.PLB
namespace Ad3.S.PLB
theorem _root_.solution (F : ℕ → ℂ → ℂ) (A : ℝ) (hA : 0 ≤ A) (hF : ∀ k, Differentiable ℂ (F k))
    (hb : ∀ k s, -1 < s.re → ‖F k s‖ ≤ A * (1 + ‖s‖) ^ 3 * ((k : ℝ) + 1) ^ (-s.re - 2)) :
    DifferentiableOn ℂ (fun s => ∑' k, F k s) (HP (-1)) := by
  intro s₀ hs₀
  have hs₀' : -1 < s₀.re := hs₀
  let U : Set ℂ := {s | (s₀.re - 1) / 2 < s.re} ∩ Metric.ball 0 (‖s₀‖ + 1)
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hmem : s₀ ∈ U := ⟨by show (s₀.re - 1) / 2 < s₀.re; linarith,
    by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  have hd : DifferentiableOn ℂ (fun s => ∑' k, F k s) U := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun k => A * (1 + (‖s₀‖ + 1)) ^ 3 * ((k : ℝ) + 1) ^ (-((s₀.re - 1) / 2) - 2))
      ((sumr _ (by linarith)).mul_left _) (fun k => (hF k).differentiableOn) hU ?_
    intro k s hs
    have h1 : (s₀.re - 1) / 2 < s.re := hs.1
    have h2 : ‖s‖ < ‖s₀‖ + 1 := by
      have := hs.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this
    refine (hb k s (by linarith)).trans ?_
    have h3 : ((k : ℝ) + 1) ^ (-s.re - 2) ≤ ((k : ℝ) + 1) ^ (-((s₀.re - 1) / 2) - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
    have h4 : (1 + ‖s‖) ^ 3 ≤ (1 + (‖s₀‖ + 1)) ^ 3 := by gcongr
    gcongr
  exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt
end Ad3.S.PLB
