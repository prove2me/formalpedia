-- Prove2me | Definitions.hex_d3.hex_49.Def_PNPMission_SDP_ZwickScalarCertificates
-- name    : PNPMission_SDP_ZwickScalarCertificates
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:19:01.942248+00:00
-- url     : https://prove2.me/theorems/d34972ba-6b79-596e-9458-b11edfbb3386
-- title:
--   SDP solver work: Zwick Scalar Certificates
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/ZwickScalarCertificates.lean`).
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/ZwickScalarCertificates.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Definitions.hex_55.hex_5e.Def_PNPMission_SDP_ZwickTrigCertificates
noncomputable section
open Set Real
namespace PNPMission.Zwick
set_option maxHeartbeats 4000000

theorem scalar_bound_0 (x : ℝ) (hx0 : (-1) ≤ x) (hx1 : x ≤ 0) :
    (-61477/250000) ≤ dualScalar 0 x := by
  exact scalar_negative_lower (-1) 0 0 (40744651/50000000) (7276522202534010626336501/10000000000000000000000000) (685946241612520851528041/1000000000000000000000000) (428716401010213236908659/625000000000000000000000) (-61477/250000) x
    (by norm_num) (by norm_num) hx0 hx1
    (by constructor; norm_num; linarith [Real.pi_gt_three])
    sc_0.2.1 (by norm_num) sc_0.2.2.1 sc_0.2.2.2
    (by norm_num) (by norm_num) (by norm_num)

theorem scalar_bound_1 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ dualScalar 0 x := by
  refine scalar_positive_lower 0 1 0 0 x
    (by norm_num) (by norm_num) hx0 hx1 ?_ ?_
  · norm_num [dualScalar]
  · have hq : Real.arcsin ((979/1000:ℝ)*1) ≤ (1365499/1000000) := by
      apply (Real.arcsin_le_iff_le_sin (x := (979/1000:ℝ)*1) (y := (1365499/1000000))
        (by constructor <;> norm_num)
        (by constructor <;> linarith [Real.pi_gt_three])).mpr
      exact le_trans (by norm_num) sc_1.1
    dsimp [dualScalar]
    nlinarith [Real.pi_gt_d6]

theorem scalar_bound_2 (x : ℝ) (hx0 : (-1/2) ≤ x) (hx1 : x ≤ 0) :
    (-177097/1000000) ≤ dualScalar (1/20) x := by
  exact scalar_negative_lower (-1/2) 0 (1/20) (51151627/100000000) (611875001896930211276271/1250000000000000000000000) (4360016480811972958353699/5000000000000000000000000) (1744006592326061946470077/2000000000000000000000000) (-177097/1000000) x
    (by norm_num) (by norm_num) hx0 hx1
    (by constructor; norm_num; linarith [Real.pi_gt_three])
    sc_2.2.1 (by norm_num) sc_2.2.2.1 sc_2.2.2.2
    (by norm_num) (by norm_num) (by norm_num)

theorem scalar_bound_3 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ dualScalar (1/20) x := by
  refine scalar_positive_lower 0 1 (1/20) 0 x
    (by norm_num) (by norm_num) hx0 hx1 ?_ ?_
  · norm_num [dualScalar]
  · have hq : Real.arcsin ((979/1000:ℝ)*1) ≤ (1365499/1000000) := by
      apply (Real.arcsin_le_iff_le_sin (x := (979/1000:ℝ)*1) (y := (1365499/1000000))
        (by constructor <;> norm_num)
        (by constructor <;> linarith [Real.pi_gt_three])).mpr
      exact le_trans (by norm_num) sc_1.1
    dsimp [dualScalar]
    nlinarith [Real.pi_gt_d6]

theorem scalar_bound_4 (x : ℝ) (hx0 : (-1) ≤ x) (hx1 : x ≤ (-1/2)) :
    (-61477/250000) ≤ dualScalar 0 x := by
  exact scalar_negative_lower (-1) (-1/2) 0 (40744651/50000000) (7276522202534010626336501/10000000000000000000000000) (685946241612520851528041/1000000000000000000000000) (428716401010213236908659/625000000000000000000000) (-61477/250000) x
    (by norm_num) (by norm_num) hx0 hx1
    (by constructor; norm_num; linarith [Real.pi_gt_three])
    sc_0.2.1 (by norm_num) sc_0.2.2.1 sc_0.2.2.2
    (by norm_num) (by norm_num) (by norm_num)

theorem scalar_bound_5 (x : ℝ) (hx0 : (-1/2) ≤ x) (hx1 : x ≤ 0) :
    (-202097/1000000) ≤ dualScalar 0 x := by
  exact scalar_negative_lower (-1/2) 0 0 (51151627/100000000) (611875001896930211276271/1250000000000000000000000) (4360016480811972958353699/5000000000000000000000000) (1744006592326061946470077/2000000000000000000000000) (-202097/1000000) x
    (by norm_num) (by norm_num) hx0 hx1
    (by constructor; norm_num; linarith [Real.pi_gt_three])
    sc_2.2.1 (by norm_num) sc_2.2.2.1 sc_2.2.2.2
    (by norm_num) (by norm_num) (by norm_num)

theorem scalar_bound_6 (x : ℝ) (hx0 : (1/2) ≤ x) (hx1 : x ≤ 1) :
    (30863/500000) ≤ dualScalar 0 x := by
  refine scalar_positive_lower (1/2) 1 0 (30863/500000) x
    (by norm_num) (by norm_num) hx0 hx1 ?_ ?_
  · have hq : Real.arcsin ((979/1000:ℝ)*(1/2)) ≤ (511519/1000000) := by
      apply (Real.arcsin_le_iff_le_sin (x := (979/1000:ℝ)*(1/2)) (y := (511519/1000000))
        (by constructor <;> norm_num)
        (by constructor <;> linarith [Real.pi_gt_three])).mpr
      exact le_trans (by norm_num) sc_3.1
    dsimp [dualScalar]
    nlinarith [Real.pi_gt_d6]
  · have hq : Real.arcsin ((979/1000:ℝ)*1) ≤ (1365499/1000000) := by
      apply (Real.arcsin_le_iff_le_sin (x := (979/1000:ℝ)*1) (y := (1365499/1000000))
        (by constructor <;> norm_num)
        (by constructor <;> linarith [Real.pi_gt_three])).mpr
      exact le_trans (by norm_num) sc_1.1
    dsimp [dualScalar]
    nlinarith [Real.pi_gt_d6]

theorem scalar_bound_7 (x : ℝ) (hx0 : (-1) ≤ x) (hx1 : x ≤ (-1/2)) :
    (-3257/62500) ≤ dualScalar (3/10) x := by
  exact scalar_negative_lower (-1) (-1/2) (3/10) (5186199/10000000) (1239204969453677352222941/2500000000000000000000000) (8685040972804751835724869/10000000000000000000000000) (33925941300044784721309/39062500000000000000000) (-3257/62500) x
    (by norm_num) (by norm_num) hx0 hx1
    (by constructor; norm_num; linarith [Real.pi_gt_three])
    sc_4.2.1 (by norm_num) sc_4.2.2.1 sc_4.2.2.2
    (by norm_num) (by norm_num) (by norm_num)

theorem scalar_bound_8 (x : ℝ) (hx0 : (-1/2) ≤ x) (hx1 : x ≤ 0) :
    (-52097/1000000) ≤ dualScalar (3/10) x := by
  exact scalar_negative_lower (-1/2) 0 (3/10) (51151627/100000000) (611875001896930211276271/1250000000000000000000000) (4360016480811972958353699/5000000000000000000000000) (1744006592326061946470077/2000000000000000000000000) (-52097/1000000) x
    (by norm_num) (by norm_num) hx0 hx1
    (by constructor; norm_num; linarith [Real.pi_gt_three])
    sc_2.2.1 (by norm_num) sc_2.2.2.1 sc_2.2.2.2
    (by norm_num) (by norm_num) (by norm_num)

theorem scalar_bound_9 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ (1/2)) :
    0 ≤ dualScalar (3/10) x := by
  refine scalar_positive_lower 0 (1/2) (3/10) 0 x
    (by norm_num) (by norm_num) hx0 hx1 ?_ ?_
  · norm_num [dualScalar]
  · have hq : Real.arcsin ((979/1000:ℝ)*(1/2)) ≤ (511519/1000000) := by
      apply (Real.arcsin_le_iff_le_sin (x := (979/1000:ℝ)*(1/2)) (y := (511519/1000000))
        (by constructor <;> norm_num)
        (by constructor <;> linarith [Real.pi_gt_three])).mpr
      exact le_trans (by norm_num) sc_3.1
    dsimp [dualScalar]
    nlinarith [Real.pi_gt_d6]

theorem scalar_bound_10 (x : ℝ) (hx0 : (-1) ≤ x) (hx1 : x ≤ (-1/2)) :
    (-2097/1000000) ≤ dualScalar (2/5) x := by
  exact scalar_negative_lower (-1) (-1/2) (2/5) (51151627/100000000) (611875001896930211276271/1250000000000000000000000) (4360016480811972958353699/5000000000000000000000000) (1744006592326061946470077/2000000000000000000000000) (-2097/1000000) x
    (by norm_num) (by norm_num) hx0 hx1
    (by constructor; norm_num; linarith [Real.pi_gt_three])
    sc_2.2.1 (by norm_num) sc_2.2.2.1 sc_2.2.2.2
    (by norm_num) (by norm_num) (by norm_num)

theorem scalar_bound_11 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ (1/2)) :
    0 ≤ dualScalar (2/5) x := by
  refine scalar_positive_lower 0 (1/2) (2/5) 0 x
    (by norm_num) (by norm_num) hx0 hx1 ?_ ?_
  · norm_num [dualScalar]
  · have hq : Real.arcsin ((979/1000:ℝ)*(1/2)) ≤ (511519/1000000) := by
      apply (Real.arcsin_le_iff_le_sin (x := (979/1000:ℝ)*(1/2)) (y := (511519/1000000))
        (by constructor <;> norm_num)
        (by constructor <;> linarith [Real.pi_gt_three])).mpr
      exact le_trans (by norm_num) sc_3.1
    dsimp [dualScalar]
    nlinarith [Real.pi_gt_d6]

theorem scalar_bound_12 (x : ℝ) (hx0 : (-1) ≤ x) (hx1 : x ≤ 0) :
    (-10087/1000000) ≤ dualScalar (2/5) x := by
  exact scalar_negative_lower (-1) 0 (2/5) (3845427/12500000) (189252947473033868385967/625000000000000000000000) (9530526239378382233207983/10000000000000000000000000) (4765263119689623030529461/5000000000000000000000000) (-10087/1000000) x
    (by norm_num) (by norm_num) hx0 hx1
    (by constructor; norm_num; linarith [Real.pi_gt_three])
    sc_5.2.1 (by norm_num) sc_5.2.2.1 sc_5.2.2.2
    (by norm_num) (by norm_num) (by norm_num)

end PNPMission.Zwick


