-- Prove2me | Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:10.338966+00:00
-- url     : https://prove2.me/theorems/512bf104-928f-5851-be71-e1a31585b8ce
-- title:
--   Coordinate Commute Raising Constant
-- statement:
--   Definitions and structural lemmas for Coordinate Commute Raising Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_1c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_3d.hex_37.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_eq_zero
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_46.hex_a7.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_ev_C
import Theorems.hex_bb.hex_2d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_ev_apply
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_36.hex_79.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_const
import Theorems.hex_e9.hex_89.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_eq_zero
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_15.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_ev_C
import Theorems.hex_3d.hex_6d.Thm_Formalism_FourierDecayAlt_P_Mx7_ev_apply
import Theorems.hex_dd.hex_bc.Thm_Formalism_FourierDecayAlt_P_Mx7_ev_eq_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
section Defs
variable (P : Par) (D : DAlg P.r)
def lA (Y : ℂ) : A P D :=
  l0A P D Y + ggiA P D * ∑ j ∈ Icc 1 (P.k - 1), (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * SS P D j
def mA (Y : ℂ) : A P D :=
  m0A P D Y + ggiA P D * ∑ j ∈ Icc 1 (P.k - 1), (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * star (SS P D j)
def fnsA : Set (A P D) :=
  Set.range (cA P D) ∪ Set.range (ciA P D) ∪ Set.range (cbA P D) ∪ Set.range (cbiA P D) ∪
    {zA P D, ziA P D, zbA P D, zbiA P D, ggA P D, ggiA P D}
def zfnsA : Set (A P D) := {zA P D, ziA P D, zbA P D, zbiA P D, ggA P D, ggiA P D}
def sitesFromD (i : ℕ) : List (Site (A P D)) := ((List.ofFn (siteA P D)).drop i).reverse
def QQlev (l i : ℕ) (Y : ℂ) : M2 (A P D) :=
  (((sitesFromD P D i).map fun σ => Ts σ (star Y)).prod)ᴴ * (startM P D l).QQ Y *
    ((sitesFromD P D i).map fun σ => Ts σ Y).prod
end Defs
def LevFns : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], (∀ x ∈ fnsA P D, ∀ y ∈ fnsA P D, x * y = y * x) ∧
    (∀ l, cA P D l * ciA P D l = 1 ∧ ciA P D l * cA P D l = 1 ∧ cbA P D l * cbiA P D l = 1 ∧ cbiA P D l * cbA P D l = 1) ∧
    zA P D * ziA P D = 1 ∧ ziA P D * zA P D = 1 ∧ zbA P D * zbiA P D = 1 ∧ zbiA P D * zbA P D = 1 ∧
    ggA P D * ggiA P D = 1 ∧ ggiA P D * ggA P D = 1 ∧ ggA P D = zA P D * zbA P D - algebraMap ℂ (A P D) (P.TT : ℂ)
def LevP : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (l : Fin P.r),
    (∀ m, pA P D l * cA P D m = cA P D m * pA P D l + (if l = m then cA P D m else 0)) ∧
    (∀ m, pA P D l * ciA P D m = ciA P D m * pA P D l - (if l = m then ciA P D m else 0)) ∧
    ∀ x ∈ Set.range (cbA P D) ∪ Set.range (cbiA P D) ∪ zfnsA P D, pA P D l * x = x * pA P D l
def LevPb : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (l : Fin P.r),
    (∀ m, pbA P D l * cbA P D m = cbA P D m * pbA P D l + (if l = m then cbA P D m else 0)) ∧
    (∀ m, pbA P D l * cbiA P D m = cbiA P D m * pbA P D l - (if l = m then cbiA P D m else 0)) ∧
    ∀ x ∈ Set.range (cA P D) ∪ Set.range (ciA P D) ∪ zfnsA P D, pbA P D l * x = x * pbA P D l
def LevPP : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (l m : Fin P.r), pA P D l * pA P D m = pA P D m * pA P D l ∧ pA P D l * pbA P D m = pbA P D m * pA P D l ∧
    pbA P D l * pbA P D m = pbA P D m * pbA P D l ∧ pA P D l * nabA P D = nabA P D * pA P D l ∧
    pbA P D l * nabA P D = nabA P D * pbA P D l ∧ pA P D l * nabsA P D = nabsA P D * pA P D l ∧
    pbA P D l * nabsA P D = nabsA P D * pbA P D l
def LevNab : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], nabA P D * zA P D = zA P D * nabA P D + 1 ∧ nabA P D * ziA P D = ziA P D * nabA P D - ziA P D * ziA P D ∧
    nabA P D * zbA P D = zbA P D * nabA P D ∧ nabA P D * zbiA P D = zbiA P D * nabA P D ∧
    nabA P D * ggA P D = ggA P D * nabA P D + zbA P D ∧
    nabA P D * ggiA P D = ggiA P D * nabA P D - zbA P D * ggiA P D * ggiA P D ∧
    ∀ x ∈ Set.range (cA P D) ∪ Set.range (ciA P D) ∪ Set.range (cbA P D) ∪ Set.range (cbiA P D),
      nabA P D * x = x * nabA P D
def LevNabs : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], nabsA P D * zbA P D = zbA P D * nabsA P D - 1 ∧ nabsA P D * zbiA P D = zbiA P D * nabsA P D + zbiA P D * zbiA P D ∧
    nabsA P D * zA P D = zA P D * nabsA P D ∧ nabsA P D * ziA P D = ziA P D * nabsA P D ∧
    nabsA P D * ggA P D = ggA P D * nabsA P D - zA P D ∧
    nabsA P D * ggiA P D = ggiA P D * nabsA P D + zA P D * ggiA P D * ggiA P D ∧
    ∀ x ∈ Set.range (cA P D) ∪ Set.range (ciA P D) ∪ Set.range (cbA P D) ∪ Set.range (cbiA P D),
      nabsA P D * x = x * nabsA P D
def LevelExists : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], ∃ L : LevelData (A P D) P.r, IsModelLevel P D L
def LevelAssemble : Prop := LevFns → LevP → LevPb → LevPP → LevNab → LevNabs → LevelExists
def StarGens : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], (∀ l, star (cA P D l) = cbA P D l ∧ star (ciA P D l) = cbiA P D l ∧ star (pA P D l) = -pbA P D l) ∧
    star (zA P D) = zbA P D ∧ star (ziA P D) = zbiA P D ∧ star (ggA P D) = ggA P D ∧ star (ggiA P D) = ggiA P D ∧
    star (nabA P D) = nabsA P D
def LevelStar : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (L : LevelData (A P D) P.r), IsModelLevel P D L → IsStarLevel L
def SSScalar : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (l : ℕ) (w : D.Pr), Commute (SS P D l) (sc P D w)
def SSShift : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (l : ℕ) (f g : Ty P → ℂ), (∀ π π', Up P l π π' → g π' = f π) →
    kap P D g * SS P D l = SS P D l * kap P D f
def SSNorm : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ l ∈ Icc 1 (P.k - 1),
    star (SS P D l) * SS P D l = (kap P D fun π => ((Nrm P l π : ℝ) : ℂ)) ∧
    SS P D l * star (SS P D l) = kap P D fun π => ((NrmDown P l π : ℝ) : ℂ)
def SSComm : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ l ∈ Icc 1 (P.k - 1), ∀ j ∈ Icc 1 (P.k - 1), j ≠ l →
    SS P D j * SS P D l * (kap P D fun π => ((rho P π j - rho P π l - 1 : ℝ) : ℂ)) =
      SS P D l * SS P D j * kap P D fun π => ((rho P π j - rho P π l + 1 : ℝ) : ℂ)
def SSMixed : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ l ∈ Icc 1 (P.k - 1), ∀ j ∈ Icc 1 (P.k - 1), j ≠ l →
    star (SS P D l) * SS P D j = SS P D j * star (SS P D l)
def NabSS : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], ∀ l ∈ Icc 1 (P.k - 1),
    nabA P D * SS P D l = SS P D l * nabA P D - zbA P D * ggiA P D * SS P D l ∧
    nabsA P D * SS P D l = SS P D l * nabsA P D - zA P D * ggiA P D * SS P D l
def Curvature : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], nabsA P D * nabA P D - nabA P D * nabsA P D =
    (kap P D fun π => ((2 * aC P π * P.TT : ℝ) : ℂ)) * ggiA P D * ggiA P D
def QQNormal : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ Y : ℂ, (∀ π, xC P π Y ≠ 0) →
    t21 P D Y = t22 P D Y * lA P D Y ∧ t12 P D Y = t22 P D Y * mA P D Y ∧
    ((∀ π, xC P π (Y + 1) ≠ 0) → t11 P D Y =
      qC P Y • (ggiA P D * kap P D fun π => (xC P π (Y + 1))⁻¹) + t22 P D Y * mA P D Y * lA P D Y) ∧
    (star Y = Y → mA P D Y = star (lA P D (Y - 1)))
def QQHerm : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ Y : ℂ, (QQr P D Y)ᴴ = QQr P D (star Y)
def QQRTTEntries : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ (u v : ℂ) (i j k l : Fin 2),
    (u - v) • (QQr P D u i j * QQr P D v k l - QQr P D v k l * QQr P D u i j) =
      QQr P D u k j * QQr P D v i l - QQr P D v k j * QQr P D u i l
def QQRTT : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → IsRTT (QQr P D)
def QQRTTOfEntries : Prop := QQRTTEntries → QQRTT
def QQDet : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → IsDet (QQr P D) (qC P)
def T21Commute : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ u v : ℂ, Commute (t21 P D u) (t21 P D v)
def QQLeading : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∃ a11 a12 a21 a22 : ℕ → A P D, ∀ Y : ℂ,
    t11 P D Y = Y ^ (P.k + 1) • (1 : A P D) + ∑ i ∈ range (P.k + 1), Y ^ i • a11 i ∧
    t12 P D Y = -(Y ^ P.k • zA P D) + ∑ i ∈ range P.k, Y ^ i • a12 i ∧
    t21 P D Y = -(Y ^ P.k • zbA P D) + ∑ i ∈ range P.k, Y ^ i • a21 i ∧
    t22 P D Y = Y ^ (P.k - 1) • ggA P D + ∑ i ∈ range (P.k - 1), Y ^ i • a22 i
def QQZeta : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ), t21 P D Y * zA P D - zA P D * t21 P D Y = -t22 P D Y ∧
    t11 P D Y * zA P D - zA P D * t11 P D Y = -t12 P D Y ∧ Commute (t12 P D Y) (zA P D) ∧ Commute (t22 P D Y) (zA P D)
def StartIsStart : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ l : ℕ, IsStart (startM P D l).QQ (startM P D l).q
def StartIsStartAssemble : Prop := QQHerm → QQRTT → QQDet → StartIsStart
def StartOK : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ (l : ℕ) (L : LevelData (A P D) P.r), IsModelLevel P D L → IsLevelStart L (startM P D l)
def StartAssemble : Prop := StartIsStart → T21Commute → SSScalar → SSShift → RhoUp → StartOK
def SitesOKM : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (l : ℕ), SitesOK (K := ℂ) (startM P D l).QQ (sitesFromD P D 0)
def ChainM : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (l : ℕ), (∀ Y, QQlev P D l P.r Y = (startM P D l).QQ Y) ∧
    ∀ (i : Fin P.r) (Y : ℂ), QQlev P D l i Y =
      (Ts (siteA P D i) (star Y))ᴴ * QQlev P D l (i + 1) Y * Ts (siteA P D i) Y
def LowerCommutes : Prop :=
  ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (l : ℕ) (i : Fin P.r), QQCommutes (K := ℂ) (QQlev P D l (i + 1)) (siteA P D i)
def LowerStart : Prop := ∀ (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)], P.OK → ∀ l i : ℕ, i ≤ P.r → IsStart (QQlev P D l i) (qC P)
section Ops
variable {r : ℕ} (D : DAlg r)
variable {D} {TT : ℝ} (hL : D.Laws TT)
include hL
theorem unit_inv_mul {f : D.R} (h : IsUnit f) : D.inv f * f = 1 := Ring.inverse_mul_cancel f h
theorem ux (v : M.Var r) : IsUnit (D.x v) := hL.unit_alt_bis v
end Ops
section Line
variable {r : ℕ} (D : DAlg r)
def nabE (a TT : ℝ) : D.Pr := D.dzP + (a : ℂ) • (D.zbP * D.ggiP TT)
def nabsE (a TT : ℝ) : D.Pr := -D.dzbP + (a : ℂ) • (D.zP * D.ggiP TT)
def ZF (f : D.R) : Prop := ∀ l : Fin r, D.ev (M.vc l) f = 0 ∧ D.ev (M.vcb l) f = 0
def CF (f : D.R) : Prop := D.ev M.vz f = 0 ∧ D.ev M.vzb f = 0
variable {D} {TT : ℝ} (hL : D.Laws TT)
include hL
theorem hz : D.inv (D.x M.vz) * D.x M.vz = 1 := unit_inv_mul hL (ux hL _)
theorem hzb : D.inv (D.x M.vzb) * D.x M.vzb = 1 := unit_inv_mul hL (ux hL _)
end Line
section Mat
variable (P : Par) (D : DAlg P.r) [hF : Fact (D.Laws P.TT)]
theorem nabA_eq : nabA P D = Matrix.diagonal fun π => nabE D (aC P π) P.TT := rfl
theorem nabsA_eq : nabsA P D = Matrix.diagonal fun π => nabsE D (aC P π) P.TT := rfl
def ioR : Matrix (Ty P) (Ty P) ℝ →+* A P D :=
  ((algebraMap ℂ D.Pr).comp Complex.ofRealHom).mapMatrix
end Mat
end
end Formalism.FourierDecayAlt.P.MAx1
end
section
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
section lead
variable {R : Type*} [Ring R] [Algebra ℂ R]
def Lead (n : ℕ) (c : R) (f : ℂ → R) : Prop :=
  ∃ a : ℕ → R, ∀ Y, f Y = Y ^ n • c + ∑ i ∈ range n, Y ^ i • a i
variable {n m : ℕ} {c d : R} {f g : ℂ → R}
theorem Lead.add (hf : Lead n c f) (hg : Lead n d g) : Lead n (c + d) fun Y => f Y + g Y := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun i => a i + b i, fun Y => ?_⟩
  beta_reduce
  rw [ha, hb]
  simp only [smul_add, sum_add_distrib]
  abel
theorem Lead.const (c : R) : Lead 0 c fun _ => c := ⟨0, fun Y => by simp⟩
theorem Lead.congr (hf : Lead n c f) (hn : n = m) (hc : c = d) (hg : ∀ Y, g Y = f Y) : Lead m d g := by
  subst hn hc
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun Y => by rw [hg, ha]⟩
theorem Lead.sum {ι : Type} (s : Finset ι) (F : ι → ℂ → R) (h : ∀ i ∈ s, Lead n 0 (F i)) :
    Lead n 0 fun Y => ∑ i ∈ s, F i Y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun Y => by simp⟩
  | insert a s ha ih =>
    exact ((h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))).congr rfl
      (add_zero 0) fun Y => sum_insert ha
end lead
end
end Formalism.FourierDecayAlt.P.MAx1.D5
namespace Formalism.FourierDecayAlt.P.MAx1
end Formalism.FourierDecayAlt.P.MAx1
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
def Good (P : Par) (Y : ℂ) : Prop :=
  ∀ π : Ty P, ∀ j ∈ Icc 1 (P.k - 1), ∀ n ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), Y + (rho P π j : ℂ) + (n : ℂ) ≠ 0
def dA (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ) : A P D := qC P Y • (ggiA P D * kap P D fun π => (xC P π (Y + 1))⁻¹)
def mt (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ) : A P D := star (lA P D (star Y))
end
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
def rr (j : ℕ) (u : ℂ) : Ty P → ℂ := fun π => (u + (rho P π j : ℂ))⁻¹
def lam (j : ℕ) (u : ℂ) : A P D := kap P D (rr P j u) * SS P D j
def abelian₂ (u : ℂ) : A P D := ∑ j ∈ Icc 1 (P.k - 1), lam P D j u
def lams (j : ℕ) (u : ℂ) : A P D := star (SS P D j) * kap P D (rr P j u)
def Lams (u : ℂ) : A P D := ∑ j ∈ Icc 1 (P.k - 1), lams P D j u
end
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
variable {B : Type*} [Ring B] [Algebra ℂ B]
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.GA
section Gauss
variable {B : Type*} [Ring B] [Algebra ℂ B]
end Gauss
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.GA
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB
open Matrix Finset Polynomial  Formalism.FourierDecayAlt
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
def pX (I : Finset ℕ) (ρ : ℕ → ℂ) : ℂ[X] := ∏ i ∈ I, (X + C (ρ i))
theorem pX_eval (I : Finset ℕ) (ρ : ℕ → ℂ) (u : ℂ) : (pX I ρ).eval u = ∏ i ∈ I, (u + ρ i) := by
  simp [pX, eval_prod]
def W1 (I : Finset ℕ) (ρ : ℕ → ℂ) (q w : ℂ[X]) (N : ℕ → ℂ) : Prop :=
  w * pX I (fun i => ρ i + 1) = q + ∑ l ∈ I, C (N l) * (pX (I.erase l) ρ * pX (I.erase l) (fun i => ρ i + 1))
theorem W1.eval {I : Finset ℕ} {ρ : ℕ → ℂ} {q w : ℂ[X]} {N : ℕ → ℂ} (h : W1 I ρ q w N) (u : ℂ) :
    w.eval u * ∏ i ∈ I, (u + (ρ i + 1)) = q.eval u +
      ∑ l ∈ I, N l * ((∏ j ∈ I.erase l, (u + ρ j)) * ∏ j ∈ I.erase l, (u + (ρ j + 1))) := by
  have := congrArg (Polynomial.eval u) h
  simpa [eval_finsetSum, pX_eval] using this
def rc (P : Par) (π : Ty P) : ℕ → ℂ := fun i => (rho P π i : ℂ)
def q1P (P : Par) : ℂ[X] :=
  ∏ i ∈ Icc 1 P.k, ((X + C (1 / 2 + (P.u i : ℂ))) * (X + C (1 / 2 + (P.u' i : ℂ))))
end
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC
open Matrix Finset Polynomial  Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
section Poly
variable {B : Type*} [Ring B] [Algebra ℂ B]
def ev (y : ℂ) : B[X] →+* B :=
  Polynomial.eval₂RingHom' (RingHom.id B) (algebraMap ℂ B y) fun a => (Algebra.commutes y a).symm
def IsPoly (f : ℂ → B) : Prop := ∃ p : B[X], ∀ y, f y = ev y p
def IsPolyS (a : ℂ → ℂ) : Prop := ∃ s : ℂ[X], ∀ y, a y = s.eval y
theorem ev_apply (y : ℂ) (p : B[X]) : ev y p = p.eval₂ (RingHom.id B) (algebraMap ℂ B y) := rfl
theorem ev_C (y : ℂ) (b : B) : ev y (C b) = b := by rw [ev_apply, Polynomial.eval₂_C]; rfl
theorem IsPoly.const (b : B) : IsPoly fun _ => b := ⟨C b, fun y => (ev_C y b).symm⟩
theorem IsPoly.add {f g : ℂ → B} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun y => f y + g y := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun y => by show f y + g y = _; rw [hp, hq, map_add]⟩
theorem IsPoly.sub {f g : ℂ → B} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun y => f y - g y := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun y => by show f y - g y = _; rw [hp, hq, map_sub]⟩
theorem IsPoly.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → B} (hf : ∀ i ∈ s, IsPoly (f i)) :
    IsPoly fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPoly.const (0 : B)
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (funext fun y => ?_ : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y) ▸ h1
    rw [Finset.sum_insert ha]
theorem IsPolyS.id : IsPolyS fun y => y := ⟨X, fun y => by simp⟩
theorem IsPolyS.sub {a b : ℂ → ℂ} (ha : IsPolyS a) (hb : IsPolyS b) : IsPolyS fun y => a y - b y := by
  obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb
  exact ⟨p - q, fun y => by show a y - b y = _; rw [hp, hq, eval_sub]⟩
theorem IsPolyS.prod {ι : Type*} (s : Finset ι) {a : ι → ℂ → ℂ} (ha : ∀ i ∈ s, IsPolyS (a i)) :
    IsPolyS fun y => ∏ i ∈ s, a i y := by
  classical
  choose! p hp using ha
  exact ⟨∏ i ∈ s, p i, fun y => by show ∏ i ∈ s, a i y = _; rw [eval_prod]; exact Finset.prod_congr rfl fun i hi => hp i hi y⟩
theorem IsPoly.dual {f : ℂ → B} (hf : IsPoly f) (φ : Module.Dual ℂ B) : IsPolyS fun y => φ (f y) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨∑ n ∈ p.support, monomial n (φ (p.coeff n)), fun y => ?_⟩
  show φ (f y) = _
  rw [hp, ev_apply]
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, RingHom.id_apply,
    map_sum, eval_finsetSum, eval_monomial]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem IsPoly.eq_zero {f : ℂ → B} (hf : IsPoly f) (S : Set ℂ) (hS : S.Finite) (h : ∀ y, y ∉ S → f y = 0) (y : ℂ) :
    f y = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  obtain ⟨s, hs⟩ := hf.dual φ
  have h0 : s = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot s (Set.Infinite.mono ?_ hS.infinite_compl)
    intro z hz
    show s.eval z = 0
    rw [← hs]
    show φ (f z) = 0
    rw [h z hz, map_zero]
  have h1 : φ (f y) = s.eval y := hs y
  rw [h1, h0, eval_zero]
end Poly
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
section Entries
variable {B : Type} [Ring B]
end Entries
end
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
def sh (i j : ℕ) (b : ℂ) : Ty P → ℂ := fun π => (b + (rho P π j : ℂ) - if j = i then 1 else 0)⁻¹
def ee (i j : ℕ) (u v : ℂ) : Ty P → ℂ :=
  (u - v) • (rr P i u * sh P i j v - rr P i v * sh P i j u) -
    (rr P i u * sh P i j u - rr P i u * sh P i j v - (rr P i v * sh P i j u - rr P i v * sh P i j v))
def FF (i j : ℕ) (u v : ℂ) : A P D :=
  (u - v) • (lam P D i u * lam P D j v - lam P D i v * lam P D j u) -
    (lam P D i u - lam P D i v) * (lam P D j u - lam P D j v)
def ccL (i j : ℕ) (u v : ℂ) : Ty P → ℂ := fun π =>
  -((u - v) ^ 2) * (rr P i u π * rr P i v π * rr P j u π * rr P j v π)
end
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L4
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
def rr1 (j : ℕ) (u : ℂ) : Ty P → ℂ := fun π => (u + (rho P π j : ℂ) + 1)⁻¹
end
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L4
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
section Abs
variable {B : Type*} [Ring B] [Algebra ℂ B]
end Abs
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
def cc : A P D := zbA P D * ggiA P D
def cz : A P D := zA P D * ggiA P D
end
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
section Abs2
variable {B : Type*} [Ring B] [Algebra ℂ B]
end Abs2
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
def hh (u : ℂ) : Ty P → ℂ := fun π => qC P u / (xC P π u * xC P π (u + 1))
end
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
section Abs3
variable {B : Type*} [Ring B] [Algebra ℂ B]
end Abs3
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
end
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
namespace Formalism.FourierDecayAlt.P.MAx1
end Formalism.FourierDecayAlt.P.MAx1
end
section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx1.D7
section PartT
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
section abs
variable {R : Type*} [Ring R] [Algebra ℂ R]
end abs
end PartT
section PartF
open  Formalism.FourierDecayAlt Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
def pa (s : Finset ℕ) (ρ : ℕ → ℂ) : ℂ[X] := ∏ i ∈ s, (X + C (ρ i))
def DD (s : Finset ℕ) (ρ : ℕ → ℂ) (c : ℂ) (q1 : ℂ[X]) (N M : ℕ → ℂ) : ℂ[X] :=
  C c * q1 + (∑ l ∈ s, C (M l) * (pa (s.erase l) ρ * pa s (fun i => ρ i + 1))) -
    (∑ l ∈ s, C (N l) * (pa s ρ * pa (s.erase l) (fun i => ρ i + 1)))
def q1P (P : Par) : ℂ[X] :=
  ∏ i ∈ Icc 1 P.k, ((X + C (1 / 2 + (P.u i : ℂ))) * (X + C (1 / 2 + (P.u' i : ℂ))))
end
end PartF
section PartA
open  Formalism.FourierDecayAlt Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
section Poly
variable {B : Type} [Ring B] [Algebra ℂ B]
noncomputable def ev (Y : ℂ) : B[X] →+* B :=
  eval₂RingHom' (RingHom.id B) (algebraMap ℂ B Y) (fun a => (Algebra.commutes Y a).symm)
theorem ev_apply (Y : ℂ) (p : B[X]) : ev Y p = eval₂ (RingHom.id B) (algebraMap ℂ B Y) p := rfl
theorem ev_eq_sum (Y : ℂ) (p : B[X]) : ev Y p = ∑ i ∈ p.support, Y ^ i • p.coeff i := by
  rw [ev_apply, eval₂_eq_sum, Polynomial.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.id_apply, ← map_pow, ← Algebra.commutes, Algebra.smul_def]
def IsPoly (F : ℂ → B) : Prop := ∃ p : B[X], ∀ Y, F Y = ev Y p
theorem IsPoly.sub {F G : ℂ → B} (hF : IsPoly F) (hG : IsPoly G) : IsPoly (fun Y => F Y - G Y) := by
  obtain ⟨p, hp⟩ := hF; obtain ⟨q, hq⟩ := hG
  exact ⟨p - q, fun Y => by show F Y - G Y = _; rw [map_sub, hp, hq]⟩
theorem IsPoly.eq_zero {F : ℂ → B} (hF : IsPoly F) {S : Set ℂ} (hS : S.Finite) (h : ∀ Y, Y ∉ S → F Y = 0)
    (Y : ℂ) : F Y = 0 := by
  obtain ⟨p, hp⟩ := hF
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have hev : ∀ Z, φ (F Z) = (∑ i ∈ p.support, monomial i (φ (p.coeff i)) : ℂ[X]).eval Z := by
    intro Z
    rw [hp, ev_eq_sum, map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, eval_monomial, smul_eq_mul, mul_comm]
  have h0 : (∑ i ∈ p.support, monomial i (φ (p.coeff i)) : ℂ[X]) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine hS.infinite_compl.mono ?_
    intro Z hZ
    show eval Z _ = 0
    rw [← hev, h Z hZ, map_zero]
  rw [hev, h0, eval_zero]
theorem IsPoly.ext {F G : ℂ → B} (hF : IsPoly F) (hG : IsPoly G) {S : Set ℂ} (hS : S.Finite)
    (h : ∀ Y, Y ∉ S → F Y = G Y) (Y : ℂ) : F Y = G Y :=
  sub_eq_zero.1 ((hF.sub hG).eq_zero hS (fun Z hZ => sub_eq_zero.2 (h Z hZ)) Y)
end Poly
section AbsDet
variable {B : Type} [Ring B] [Algebra ℂ B]
end AbsDet
end PartA
section PartB
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
section abs2
variable {R : Type*} [Ring R] [Algebra ℂ R]
end abs2
noncomputable def ti (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ) : A P D := ggiA P D * kap P D fun π => (xC P π Y)⁻¹
noncomputable def Ul (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ) : A P D :=
  ∑ j ∈ Icc 1 (P.k - 1), (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * SS P D j
noncomputable def Um (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ) : A P D :=
  ∑ j ∈ Icc 1 (P.k - 1), (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * star (SS P D j)
end PartB
section PartC
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable def bb (P : Par) (u : ℂ) (j : ℕ) : Ty P → ℂ := fun π => (u + (rho P π j : ℂ))⁻¹
def Det8 (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ) : Prop :=
  t11 P D (Y + 1) * t21 P D Y - t21 P D (Y + 1) * t11 P D Y = 0 ∧
  t11 P D (Y + 1) * t22 P D Y - t21 P D (Y + 1) * t12 P D Y = algebraMap ℂ (A P D) (qC P Y) ∧
  t12 P D (Y + 1) * t21 P D Y - t22 P D (Y + 1) * t11 P D Y = -algebraMap ℂ (A P D) (qC P Y) ∧
  t12 P D (Y + 1) * t22 P D Y - t22 P D (Y + 1) * t12 P D Y = 0 ∧
  t11 P D Y * t12 P D (Y + 1) - t12 P D Y * t11 P D (Y + 1) = 0 ∧
  t11 P D Y * t22 P D (Y + 1) - t12 P D Y * t21 P D (Y + 1) = algebraMap ℂ (A P D) (qC P Y) ∧
  t21 P D Y * t12 P D (Y + 1) - t22 P D Y * t11 P D (Y + 1) = -algebraMap ℂ (A P D) (qC P Y) ∧
  t21 P D Y * t22 P D (Y + 1) - t22 P D Y * t21 P D (Y + 1) = 0
end PartC
section PartD
open  Formalism.FourierDecayAlt Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable def badSet (P : Par) : Finset ℂ :=
  (Finset.univ : Finset (Ty P)).biUnion fun π => (Icc 1 (P.k - 1)).biUnion fun i =>
    {-(rho P π i : ℂ), -(rho P π i : ℂ) - 1, -(rho P π i : ℂ) - 2}
end PartD
end Formalism.FourierDecayAlt.P.MAx1.D7
namespace Formalism.FourierDecayAlt.P.MAx1
end Formalism.FourierDecayAlt.P.MAx1
end
section
open  Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt Matrix Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
noncomputable section
section Abstract
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
def sStar (σ : Site A) : Site A := ⟨star σ.p, -star σ.ci, -star σ.c⟩
end Abstract
section Lev
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
def G (l : Fin r) : Set A := {L.p l, L.c l, L.ci l, -L.pb l, L.cb l, L.cbi l}
end Lev
noncomputable def Cen (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (i : Fin P.r) : Subalgebra ℂ (A P D) := Subalgebra.centralizer ℂ (ops (siteA P D i))
def Ent {A : Type} [Ring A] [Algebra ℂ A] (C : Subalgebra ℂ A) (M : M2 A) : Prop := ∀ a b, M a b ∈ C
section Ent
variable {A : Type} [Ring A] [Algebra ℂ A] {C : Subalgebra ℂ A}
theorem Ent.Ts {σ : Site A} (hp : σ.p ∈ C) (hc : σ.c ∈ C) (hci : σ.ci ∈ C) (Y : ℂ) : Ent C (Ts σ Y) := by
  intro a b
  fin_cases a <;> fin_cases b
  · show algebraMap ℂ A Y + σ.p ∈ C
    exact add_mem (C.algebraMap_mem Y) hp
  · show -σ.c ∈ C
    exact neg_mem hc
  · exact hci
  · exact zero_mem C
end Ent
end
end Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
namespace Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.YangianSpanCharacter.T
end Formalism.FourierDecayAlt.P.MAx1
end
section
namespace Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
def sg (v : M.Var r) : ℂ := if (ofLex v).2 = 0 then -Complex.I else Complex.I
def zLC (w : M.Var r) : E r →L[ℂ] ℂ :=
  if h : ((ofLex w).1 : ℕ) < r then
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) ⟨_, h⟩).comp (ContinuousLinearMap.fst ℂ _ _)
  else ContinuousLinearMap.snd ℂ _ _
def cL (w : M.Var r) : E r →L[ℝ] ℂ :=
  if (ofLex w).2 = 0 then (zLC w).restrictScalars ℝ
  else (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((zLC w).restrictScalars ℝ)
def dl (v w : M.Var r) : ℂ := if ((ofLex v).1 : ℕ) = (ofLex w).1 then 1 else 0
def WL (w : M.Var r) : (E r →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (dirE w) + sg w • ContinuousLinearMap.apply ℝ ℂ (Complex.I • dirE w))
def ggQ (r : ℕ) (TT : ℝ) : SmQ r TT := (anQ r TT).gg TT
end
end Formalism.FourierDecayAlt.P.MAx1.An
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt MAx1.An
open scoped ComplexConjugate
end Formalism.FourierDecayAlt.P
end
section
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
end Formalism.FourierDecayAlt.P.MAx1
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1
end Formalism.FourierDecayAlt.P
end


