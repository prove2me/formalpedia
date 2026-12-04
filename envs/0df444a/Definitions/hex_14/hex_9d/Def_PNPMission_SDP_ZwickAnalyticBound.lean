-- Prove2me | Definitions.hex_14.hex_9d.Def_PNPMission_SDP_ZwickAnalyticBound
-- name    : PNPMission_SDP_ZwickAnalyticBound
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:19:50.851447+00:00
-- url     : https://prove2.me/theorems/149d635c-5860-5a4b-899b-ff17b6fe846f
-- title:
--   SDP solver work: Zwick Analytic Bound
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/ZwickAnalyticBound.lean`).
--
--   - Full local rounding inequality, proved in the Lean kernel from rational
--   trigonometric enclosures. No Python result or numerical oracle is imported.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/ZwickAnalyticBound.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Definitions.hex_d3.hex_49.Def_PNPMission_SDP_ZwickScalarCertificates

noncomputable section
open Real
namespace PNPMission.Zwick

def residual (a b d : ℝ) : ℝ :=
  3*(1-(4543/5000:ℝ))*Real.pi/2+dualScalar 0 a+dualScalar 0 b+dualScalar 0 d

theorem residual_of_dual (a b d lam A B D : ℝ)
    (hs : -1 ≤ a+b+d) (hlam : 0 ≤ lam)
    (ha : A ≤ dualScalar lam a) (hb : B ≤ dualScalar lam b) (hd : D ≤ dualScalar lam d)
    (hn : 0 ≤ 3*(1-(4543/5000:ℝ))*(3141592/1000000)/2+A+B+D-lam) :
    0 ≤ residual a b d := by
  have hp : 3*(1-(4543/5000:ℝ))*(3141592/1000000)/2 ≤
      3*(1-(4543/5000:ℝ))*Real.pi/2 := by linarith [Real.pi_gt_d6]
  have hm := mul_le_mul_of_nonneg_left hs hlam
  have heq : residual a b d = 3*(1-(4543/5000:ℝ))*Real.pi/2 +
      dualScalar lam a+dualScalar lam b+dualScalar lam d+lam*(a+b+d) := by
    unfold residual dualScalar
    ring
  rw [heq]
  nlinarith

private theorem residual_sorted (a b d : ℝ)
    (ha : -1 ≤ a) (hd : d ≤ 1) (hab : a ≤ b) (hbd : b ≤ d)
    (hs : -1 ≤ a+b+d) : 0 ≤ residual a b d := by
  by_cases hb0 : 0 ≤ b
  · by_cases ha0 : a ≤ 0
    · exact residual_of_dual a b d 0 (-61477/250000) 0 0 hs (by norm_num)
        (scalar_bound_0 a ha ha0) (scalar_bound_1 b hb0 (by linarith))
        (scalar_bound_1 d (by linarith) hd) (by norm_num)
    · exact residual_of_dual a b d 0 0 0 0 hs (by norm_num)
        (scalar_bound_1 a (by linarith) (by linarith))
        (scalar_bound_1 b hb0 (by linarith)) (scalar_bound_1 d (by linarith) hd) (by norm_num)
  by_cases hd0 : d ≤ 0
  · exact residual_of_dual a b d (2/5) (-10087/1000000) (-10087/1000000) (-10087/1000000)
      hs (by norm_num) (scalar_bound_12 a ha (by linarith))
      (scalar_bound_12 b (by linarith) (by linarith))
      (scalar_bound_12 d (by linarith) hd0) (by norm_num)
  by_cases ha2 : -1/2 ≤ a
  · exact residual_of_dual a b d (1/20) (-177097/1000000) (-177097/1000000) 0 hs
      (by norm_num) (scalar_bound_2 a ha2 (by linarith))
      (scalar_bound_2 b (by linarith) (by linarith))
      (scalar_bound_3 d (by linarith) hd) (by norm_num)
  by_cases hb2 : -1/2 ≤ b
  · by_cases hd2 : 1/2 ≤ d
    · exact residual_of_dual a b d 0 (-61477/250000) (-202097/1000000) (30863/500000) hs
        (by norm_num) (scalar_bound_4 a ha (by linarith))
        (scalar_bound_5 b hb2 (by linarith)) (scalar_bound_6 d hd2 hd) (by norm_num)
    · exact residual_of_dual a b d (3/10) (-3257/62500) (-52097/1000000) 0 hs
        (by norm_num) (scalar_bound_7 a ha (by linarith))
        (scalar_bound_8 b hb2 (by linarith)) (scalar_bound_9 d (by linarith) (by linarith))
        (by norm_num)
  · by_cases hd2 : 1/2 ≤ d
    · exact residual_of_dual a b d 0 (-61477/250000) (-61477/250000) (30863/500000) hs
        (by norm_num) (scalar_bound_4 a ha (by linarith))
        (scalar_bound_4 b (by linarith) (by linarith)) (scalar_bound_6 d hd2 hd) (by norm_num)
    · exact residual_of_dual a b d (2/5) (-2097/1000000) (-2097/1000000) 0 hs
        (by norm_num) (scalar_bound_10 a ha (by linarith))
        (scalar_bound_10 b (by linarith) (by linarith))
        (scalar_bound_11 d (by linarith) (by linarith)) (by norm_num)

theorem residual_nonneg (a b d : ℝ)
    (ha0 : -1 ≤ a) (ha1 : a ≤ 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1)
    (hd0 : -1 ≤ d) (hd1 : d ≤ 1) (hs : -1 ≤ a+b+d) :
    0 ≤ residual a b d := by
  have perm (x y z : ℝ) (h : 0 ≤ residual x y z)
      (heq : residual a b d = residual x y z) : 0 ≤ residual a b d := heq.symm ▸ h
  rcases le_total a b with hab | hba
  · rcases le_total b d with hbd | hdb
    · exact residual_sorted a b d ha0 hd1 hab hbd hs
    · rcases le_total a d with had | hda
      · apply perm a d b (residual_sorted a d b ha0 hb1 had hdb (by linarith))
        unfold residual
        ring
      · apply perm d a b (residual_sorted d a b hd0 hb1 hda hab (by linarith))
        unfold residual
        ring
  · rcases le_total a d with had | hda
    · apply perm b a d (residual_sorted b a d hb0 hd1 hba had (by linarith))
      unfold residual
      ring
    · rcases le_total b d with hbd | hdb
      · apply perm b d a (residual_sorted b d a hb0 ha1 hbd hda (by linarith))
        unfold residual
        ring
      · apply perm d b a (residual_sorted d b a hd0 ha1 hdb hba (by linarith))
        unfold residual
        ring

/-- Full local rounding inequality, proved in the Lean kernel from rational
trigonometric enclosures. No Python result or numerical oracle is imported. -/
theorem analytic_bound : AnalyticBound (979/1000) (4543/5000) := by
  intro a b d ha0 ha1 hb0 hb1 hd0 hd1 hlocal
  have h := residual_nonneg a b d ha0 ha1 hb0 hb1 hd0 hd1 hlocal.1
  unfold roundedScore score
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)).mpr
  rw [Real.arccos_eq_pi_div_two_sub_arcsin,
    Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  dsimp [residual,dualScalar] at h
  nlinarith

end PNPMission.Zwick


