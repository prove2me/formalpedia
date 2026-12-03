-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.absC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:02.964632+00:00
-- url     : https://prove2.me/submissions/74a3776b-56e8-4f5e-a4e6-6f3268f4c6f2

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1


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
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
variable {R : Type*} [Ring R] [Algebra ℂ R]
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (G Gi z zb N Ns K : R) (t : ℂ) (hGGi : G * Gi = 1) (hGdef : G = z * zb - algebraMap ℂ R t)
    (czzb : z * zb = zb * z) (cGiz : Gi * z = z * Gi) (cGizb : Gi * zb = zb * Gi)
    (nz : N * z = z * N + 1) (nGi : N * Gi = Gi * N - zb * Gi * Gi)
    (nszb : Ns * zb = zb * Ns - 1) (nsGi : Ns * Gi = Gi * Ns + z * Gi * Gi)
    (hcurv : Ns * N - N * Ns = K * Gi * Gi) (cu cv : ℂ) :
    (-Ns - cu • (z * Gi)) * (-N - cv • (zb * Gi)) - (-N - cv • (zb * Gi)) * (-Ns - cu • (z * Gi)) =
      K * Gi * Gi + ((cu + cv) * t) • (Gi * Gi) := by
  have hzz : z * zb = G + t • 1 := by rw [hGdef, Algebra.algebraMap_eq_smul_one]; abel
  have w1 : z * zb * Gi * Gi = Gi + t • (Gi * Gi) := by
    rw [hzz, add_mul, add_mul, hGGi, one_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
  have k1 : Ns * (zb * Gi) = (zb * Gi) * Ns + t • (Gi * Gi) := by
    calc Ns * (zb * Gi) = (Ns * zb) * Gi := (mul_assoc _ _ _).symm
      _ = zb * (Ns * Gi) - Gi := by rw [nszb, sub_mul, one_mul, mul_assoc]
      _ = zb * Gi * Ns + (zb * z) * Gi * Gi - Gi := by rw [nsGi, mul_add]; simp only [mul_assoc]
      _ = _ := by rw [← czzb, w1]; abel
  have k2 : N * (z * Gi) = (z * Gi) * N - t • (Gi * Gi) := by
    calc N * (z * Gi) = (N * z) * Gi := (mul_assoc _ _ _).symm
      _ = z * (N * Gi) + Gi := by rw [nz, add_mul, one_mul, mul_assoc]
      _ = z * Gi * N - (z * zb) * Gi * Gi + Gi := by rw [nGi, mul_sub]; simp only [mul_assoc]
      _ = _ := by rw [w1]; abel
  have k3 : (z * Gi) * (zb * Gi) = (zb * Gi) * (z * Gi) := by
    calc (z * Gi) * (zb * Gi) = z * (Gi * zb) * Gi := by simp only [mul_assoc]
      _ = (z * zb) * Gi * Gi := by rw [cGizb]; simp only [mul_assoc]
      _ = zb * (z * Gi) * Gi := by rw [czzb]; simp only [mul_assoc]
      _ = zb * (Gi * z) * Gi := by rw [cGiz]
      _ = _ := by simp only [mul_assoc]
  have ex : (-Ns - cu • (z * Gi)) * (-N - cv • (zb * Gi)) - (-N - cv • (zb * Gi)) * (-Ns - cu • (z * Gi)) =
      (Ns * N - N * Ns) + cv • (Ns * (zb * Gi) - (zb * Gi) * Ns) - cu • (N * (z * Gi) - (z * Gi) * N) +
        (cu * cv) • ((z * Gi) * (zb * Gi) - (zb * Gi) * (z * Gi)) := by
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
    module
  rw [ex, hcurv, k1, k2, k3]
  module
end Formalism.FourierDecayAlt.P.MAx1.D7
