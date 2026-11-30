-- Prove2me | Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
-- name    : Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:02:46.112724+00:00
-- url     : https://prove2.me/theorems/2880863c-b3bc-5eac-85a6-c1c000ddb8f5
-- title:
--   Log Discriminant Le Square Size Family
-- statement:
--   Definitions and structural lemmas for Log Discriminant Le Square Size Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DIV
open Formalism.BasicNotions
structure JetSit (D : D7) (P : ModuliIntegralCharts.Prov D) (l q DF : ℕ) where
  w : P.Dat
  y : (P.loc w l).Pt (P.loc w l).Xm
  nW : ℕ
  hq : ModuliIntegralCharts.NHyp D l q
  hDF : 3 * DF + 2 ≤ q
  sg : (P.loc w l).At y ((P.loc w l).latStd nW) q → (P.loc w l).Th y ((P.loc w l).latStd nW) q
  hsg : (P.loc w l).SymLift y ((P.loc w l).latStd nW) q sg
  ev : (P.loc w l).Jet y ((P.loc w l).latStd nW) q DF →ₗ[((P.loc w l).fld y).C] ((P.loc w l).fld y).C
namespace JetSit
variable {D : D7} {P : ModuliIntegralCharts.Prov D} {l q DF : ℕ} (S : JetSit D P l q DF)
def thetaNorms : Set ℝ :=
  Set.range fun x => ‖S.ev ((P.loc S.w l).jet S.y ((P.loc S.w l).latStd S.nW) q DF
    ((P.loc S.w l).act S.y ((P.loc S.w l).latStd S.nW) q (S.sg x)
      ((P.loc S.w l).vth S.y ((P.loc S.w l).latStd S.nW) q)))‖
def germNorms : Set ℝ :=
  (fun v => ‖S.ev v‖) '' ((P.loc S.w l).intJet S.y ((P.loc S.w l).latStd S.nW) q DF : Set _)
end JetSit
section A5
variable {D : D7} (L : SizeData₂ D) {V : DivX D} {Lc : placeRankTwoOne.Loc D V} (X : sizeConstantAtParamsWeight.Loc D V Lc)
structure TieJet (P : ModuliIntegralCharts.Prov D) where
  sit : ∀ s : X.ThF, (X.thF s).l.Prime → Nat.Coprime (X.thF s).l (X.thF s).q →
    JetSit D P (X.thF s).l (X.thF s).q (X.thF s).DF
  phic_eq : ∀ s h1 h2, (X.thF s).phic = (P.loc (sit s h1 h2).w (X.thF s).l).phiCy (sit s h1 h2).y
  theta_def : ∀ s h1 h2, IsLUB (sit s h1 h2).thetaNorms (((X.thF s).l : ℝ) ^ (-(X.thF s).minVTheta))
  nuLoc_def : ∀ s h1 h2, IsLUB (sit s h1 h2).germNorms (((X.thF s).l : ℝ) ^ (-(X.thF s).nuLoc))
  rk_le : ∀ s h1 h2, (P.loc (sit s h1 h2).w (X.thF s).l).dP (sit s h1 h2).y ≤ 2 * D.R.f * D.R.r
def FieldSizeClauses (CP AP Crr : ℝ) : Prop :=
  (∀ s : X.ThF, (X.thF s).l.Prime → 0 < (X.thF s).q →
    (X.thF s).lamQ ^ 2 ≤ sizeConstantAtParamsWeight.RR D Crr * sizeConstantAtParamsWeight.PP D L CP AP * (X.thF s).phic ∧
    ((X.thF s).r1.Prime → (X.thF s).r1 ≠ 2 → jacobiSym (-(D.host.d : ℤ)) (X.thF s).r1 = 1 →
      Nat.Coprime (X.thF s).r1 (X.thF s).q → ((X.thF s).r1 : ℝ) ≤ L.sc.L →
      ((X.thF s).r1 : ℝ) ^ (-(4 : ℤ)) * (X.thF s).phic -
        (if (X.thF s).l = (X.thF s).r1 then sizeConstantAtParamsWeight.PP D L CP AP else 0) ≤ (X.thF s).vTau)) ∧
  (∀ s : X.ThA, 0 < (X.thA s).q → sizeConstantAtParamsWeight.QNorm D (X.thA s).q → sizeConstantAtParamsWeight.TheoremI2Hypotheses D L CP AP Crr (X.thA s).q (X.thA s).DF →
    -(sizeConstantAtParamsWeight.PP D L CP AP * (X.thA s).DF) -
        sizeConstantAtParamsWeight.RR D Crr * sizeConstantAtParamsWeight.PP D L CP AP * ((X.thA s).DF : ℝ) ^ 2 / ((X.thA s).q : ℝ) * (X.thA s).phic
      ≤ (X.thA s).logThetaMax ∧
    ((X.thA s).r1.Prime → (X.thA s).r1 ≠ 2 → jacobiSym (-(D.host.d : ℤ)) (X.thA s).r1 = 1 →
      Nat.Coprime (X.thA s).r1 (X.thA s).q → ((X.thA s).r1 : ℝ) ≤ L.sc.L →
      ((X.thA s).r1 : ℝ) ^ (-(4 : ℤ)) * (X.thA s).phic - sizeConstantAtParamsWeight.PP D L CP AP ≤ (X.thA s).cuspVal))
end A5
section A5F
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Y : sizeConstantAtParamsWeight.LocF Fm)
end A5F
section A5ab
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Y : sizeConstantAtParamsWeight.LocF Fm)
  (XF : IntegralModelsLocalData.ProvF Fm) (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P))
def BoundaryLocalHypothesesAlongFamily : Prop :=
  ∀ x hx (i : Fm.Ix x), BoundaryLocalData.adm3 (Fm.D x i) (XF x hx i).P (YF x hx i) ∧
    BoundaryLocalData.ArchimedeanSignatureMatching (Fm.D x i) (XF x hx i).P (YF x hx i) ∧ BoundaryLocalData.adm5 (Fm.D x i) (XF x hx i).P (YF x hx i) ∧
    BoundaryLocalData.adm6 (Fm.D x i) (XF x hx i).P ∧ BoundaryLocalData.adm7 (Fm.D x i) (XF x hx i).P (YF x hx i) ∧
    BoundaryLocalData.adm8 (Fm.D x i) (XF x hx i).P (YF x hx i) ∧ BoundaryLocalData.adm9 (Fm.D x i) (XF x hx i).P (YF x hx i) ∧
    BoundaryLocalData.adm10 (Fm.D x i) (XF x hx i).P (YF x hx i) ∧ BoundaryLocalData.adm11 (Fm.D x i) (XF x hx i).P (YF x hx i) ∧
    BoundaryLocalData.adm12 (Fm.D x i) (XF x hx i).P (YF x hx i)
end A5ab
section SizesF
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def CsFn (l : List ℝ) : ℝ := max (l.getD 6 0 + 1) (max (l.getD 13 0) (max (l.getD 1 0) 0))
end SizesF
section ParF
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end ParF
section L3F
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end L3F
end Formalism.MainNotions.DIV
end
noncomputable section
namespace Formalism.MainNotions.DIV
open Formalism.BasicNotions
def sgR (D : D7) (τ : D.what₂.Tau) (i : ℕ) : ℝ := ((DV.sigPar D τ i : ℚ) : ℝ)
section Clauses
variable (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hK : DV.KapDef D) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include P hK h1 h2
end Clauses
end Formalism.MainNotions.DIV
end


