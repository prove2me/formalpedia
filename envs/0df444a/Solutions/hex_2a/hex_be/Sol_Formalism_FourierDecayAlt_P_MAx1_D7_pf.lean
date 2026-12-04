-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:13:30.812931+00:00
-- url     : https://prove2.me/submissions/2be6f556-29ea-4a44-8f33-251705d09d64

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_1d.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_q_polynomial_monic
import Theorems.hex_61.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_natDegree_q1_polynomial
import Theorems.hex_29.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pf_abs
import Theorems.hex_db.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_q_polynomial_monic
import Theorems.hex_da.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_natDegree_q1_polynomial
import Theorems.hex_e5.hex_d7.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_qC_eq
import Theorems.hex_b2.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_rhoC_inj
import Theorems.hex_92.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_moduleH1Alt
import Theorems.hex_10.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_residue_quadratic_identity
import Theorems.hex_5b.hex_d7.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_double_root_of_adjacent_rho
import Theorems.hex_51.hex_7d.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_modE
import Theorems.hex_15.hex_ba.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_natDegree_q1_polynomial
import Theorems.hex_af.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_q_polynomial_monic
import Theorems.hex_8b.hex_ff.Thm_Formalism_FourierDecayAlt_P_Mx7_double_root_of_adjacent_rho
import Theorems.hex_f7.hex_70.Thm_Formalism_FourierDecayAlt_P_Mx7_modE
import Theorems.hex_23.hex_1e.Thm_Formalism_FourierDecayAlt_P_Mx7_moduleH1Alt
import Theorems.hex_62.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx7_natDegree_q1_polynomial
import Theorems.hex_22.hex_29.Thm_Formalism_FourierDecayAlt_P_Mx7_pf_abs
import Theorems.hex_cd.hex_94.Thm_Formalism_FourierDecayAlt_P_Mx7_qC_eq
import Theorems.hex_90.hex_3f.Thm_Formalism_FourierDecayAlt_P_Mx7_q_polynomial_monic
import Theorems.hex_c4.hex_86.Thm_Formalism_FourierDecayAlt_P_Mx7_residue_quadratic_identity
import Theorems.hex_25.hex_fe.Thm_Formalism_FourierDecayAlt_P_Mx7_rhoC_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (P : Par) (hP : P.OK) (π : Ty P) (u : ℂ) (h0 : xC P π (u - 1) ≠ 0) (h1 : xC P π u ≠ 0)
    (h2 : xC P π (u + 1) ≠ 0) :
    qC P (u - 1) * ((xC P π (u - 1))⁻¹ * (xC P π u)⁻¹) - qC P u * ((xC P π u)⁻¹ * (xC P π (u + 1))⁻¹) =
      (2 * (aC P π : ℂ) + 2 * u) * (P.TT : ℂ) + ∑ l ∈ Icc 1 (P.k - 1),
        ((Nrm P l π : ℂ) * ((u + rho P π l)⁻¹ * (u + rho P π l + 1)⁻¹) -
          (NrmDown P l π : ℂ) * ((u + rho P π l)⁻¹ * (u + rho P π l - 1)⁻¹)) := by
  obtain ⟨r, hr⟩ := pf_abs (Icc 1 (P.k - 1)) (fun i => (rho P π i : ℂ)) (rhoC_inj P hP π)
    (-((P.T : ℂ) * P.T')) (q1P P) (fun l => (Nrm P l π : ℂ)) (fun l => (NrmDown P l π : ℂ))
    (moduleH1Alt P hP π) (residue_quadratic_identity P hP π) (double_root_of_adjacent_rho P hP π) (q_polynomial_monic P)
    (by rw [natDegree_q1_polynomial, Nat.card_Icc]; have := hP.k_pos; omega) (2 * (aC P π : ℂ) + 1) (modE P hP π)
  have f0 : ∀ i ∈ Icc 1 (P.k - 1), u - 1 + (rho P π i : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.1 h0
  have f1 : ∀ i ∈ Icc 1 (P.k - 1), u + (rho P π i : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.1 h1
  have f2 : ∀ i ∈ Icc 1 (P.k - 1), u + 1 + (rho P π i : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.1 h2
  have E0 := hr (u - 1) f0 (fun i hi h => f1 i hi (by linear_combination h))
  have E1 := hr u f1 (fun i hi h => f2 i hi (by linear_combination h))
  have p0 : ∏ i ∈ Icc 1 (P.k - 1), (u - 1 + ((rho P π i : ℂ) + 1)) = xC P π u :=
    Finset.prod_congr rfl (fun i _ => by ring)
  have p1 : ∏ i ∈ Icc 1 (P.k - 1), (u + ((rho P π i : ℂ) + 1)) = xC P π (u + 1) :=
    Finset.prod_congr rfl (fun i _ => by ring)
  have x0 : ∏ i ∈ Icc 1 (P.k - 1), (u - 1 + (rho P π i : ℂ)) = xC P π (u - 1) := rfl
  have x1 : ∏ i ∈ Icc 1 (P.k - 1), (u + (rho P π i : ℂ)) = xC P π u := rfl
  rw [p0, x0, ← qC_eq] at E0
  rw [p1, x1, ← qC_eq] at E1
  rw [E0, E1]
  have T : ∀ l ∈ Icc 1 (P.k - 1),
      ((Nrm P l π : ℂ) * ((u + rho P π l)⁻¹ * (u + rho P π l + 1)⁻¹) -
          (NrmDown P l π : ℂ) * ((u + rho P π l)⁻¹ * (u + rho P π l - 1)⁻¹)) =
      -((NrmDown P l π : ℂ) * (u - 1 + (rho P π l : ℂ))⁻¹) + (Nrm P l π : ℂ) * (u - 1 + ((rho P π l : ℂ) + 1))⁻¹ +
        (NrmDown P l π : ℂ) * (u + (rho P π l : ℂ))⁻¹ - (Nrm P l π : ℂ) * (u + ((rho P π l : ℂ) + 1))⁻¹ := by
    intro l hl
    rw [show u - 1 + ((rho P π l : ℂ) + 1) = u + rho P π l by ring,
      show u + ((rho P π l : ℂ) + 1) = u + rho P π l + 1 by ring,
      show u - 1 + (rho P π l : ℂ) = u + rho P π l - 1 by ring]
    have hx := mul_inv_cancel₀ (f1 l hl)
    have hy : (u + rho P π l + 1) * (u + rho P π l + 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (fun h => f2 l hl (by linear_combination h))
    have hz : (u + rho P π l - 1) * (u + rho P π l - 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (fun h => f0 l hl (by linear_combination h))
    have hxy : (u + rho P π l)⁻¹ * (u + rho P π l + 1)⁻¹ = (u + rho P π l)⁻¹ - (u + rho P π l + 1)⁻¹ := by
      linear_combination (-(u + rho P π l + 1)⁻¹) * hx + (u + rho P π l)⁻¹ * hy
    have hxz : (u + rho P π l)⁻¹ * (u + rho P π l - 1)⁻¹ = (u + rho P π l - 1)⁻¹ - (u + rho P π l)⁻¹ := by
      linear_combination (u + rho P π l - 1)⁻¹ * hx - (u + rho P π l)⁻¹ * hz
    linear_combination (Nrm P l π : ℂ) * hxy - (NrmDown P l π : ℂ) * hxz
  rw [Finset.sum_congr rfl T, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  have hTT : (P.TT : ℂ) = (P.T : ℂ) * P.T' := by unfold Par.TT; push_cast; ring
  rw [hTT]
  ring
end Formalism.FourierDecayAlt.P.MAx1.D7
