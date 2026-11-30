-- Prove2me | Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:05:18.552048+00:00
-- url     : https://prove2.me/theorems/5140cf3d-4470-54e3-b475-b9bb7d372f67
-- title:
--   Standing Hypotheses Hold Family
-- statement:
--   Definitions and structural lemmas for Standing Hypotheses Hold Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
section Record
variable {D : D7} (L : SizeData₂ D)
end Record
section S7real
end S7real
section S7
variable {D : D7}
variable (L : SizeData₂ D)
end S7
section Count
open Finset
variable {D : D7}
end Count
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def Win (C0 x : ℝ) (i : Fm.Ix x) : Prop :=
  ∀ u, C0⁻¹ ≤ ((Fm.D x i).duS u : ℝ) * Formalism.MainNotions.GamOf (Fm.L x i) ^ 2 / (Fm.D x i).what₂.Dstar ∧
    ((Fm.D x i).duS u : ℝ) * Formalism.MainNotions.GamOf (Fm.L x i) ^ 2 / (Fm.D x i).what₂.Dstar ≤ C0
def StandingHypothesesWithConstants (Cg cb Cu cT CT C0 : ℝ) : Prop :=
  OwnEv Fm fun C' Cl x i => Win Fm C0 x i → AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl Cg cb Cu cT CT
def ThmSOwn (Cg cb Cu cT CT C0 : ℝ) : Prop :=
  OwnEv Fm fun C' Cl x i => AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl Cg cb Cu cT CT → AdmissibleBoundsFromSource.Conclusion1 (Fm.D x i) (Fm.L x i)
def CountOwn (Cg cb Cu cT CT C0 c : ℝ) : Prop :=
  OwnEv Fm fun C' Cl x i => FrobeniusProjectedBounds.adm7 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 c
end Family
section Data
variable {D : D7}
theorem k_pos : 0 < D.R.k := by
  have := D.R.m_add_three_le_k; omega
variable (L : SizeData₂ D)
variable (P : ParameterChoice' D L)
end Data
section Hyp
variable {D : D7} (L : SizeData₂ D)
def XX : ℝ := L.sc.x ^ szTh L
variable (P : ParameterChoice' D L)
end Hyp
section PureX
theorem pX_pow {X : ℝ} (h1 : 1 ≤ X) {a b : ℕ} (h : a ≤ b) : X ^ a ≤ X ^ b := pow_le_pow_right₀ h1 h
theorem pX_div {X θ : ℝ} (_hθ : 0 < θ) (h2 : 2 ≤ X) (h3 : 5 / θ ≤ X) : 5 * (X / θ) ≤ X ^ 2 := by
  have : 5 * (X / θ) = X * (5 / θ) := by ring
  rw [this, sq]
  exact mul_le_mul_of_nonneg_left h3 (by linarith)
theorem permutedRowProductSplitSum {X θ Cl : ℝ} (hθ : 0 < θ) (h2 : 2 ≤ X) (h3 : 5 / θ ≤ X) (hCl : Cl ≤ X) (_hCl0 : 0 < Cl) :
    Cl * (1 + 3 * (X / θ) + X ^ 21) ≤ X ^ 100 := by
  have h1 : 1 ≤ X := by linarith
  have a := pX_div hθ h2 h3
  have hXθ : 0 ≤ X / θ := by positivity
  have b : X ^ 2 ≤ X ^ 21 := pX_pow h1 (by norm_num)
  have c : (1 : ℝ) ≤ X ^ 21 := one_le_pow₀ h1
  have d : 1 + 3 * (X / θ) + X ^ 21 ≤ 3 * X ^ 21 := by linarith
  have e : 3 * X ^ 21 ≤ X ^ 23 := by
    have : X ^ 23 = X ^ 2 * X ^ 21 := by ring
    rw [this]
    have : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have f : Cl * (1 + 3 * (X / θ) + X ^ 21) ≤ X * X ^ 23 :=
    mul_le_mul hCl (le_trans d e) (by positivity) (by linarith)
  have g : X * X ^ 23 = X ^ 24 := by ring
  rw [g] at f
  exact le_trans f (pX_pow h1 (by norm_num))
end PureX
section Hyp2
variable {D : D7} (L : SizeData₂ D)
end Hyp2
section Hyp3
variable {D : D7} (L : SizeData₂ D)
variable (P : ParameterChoice' D L)
end Hyp3
section Hyp4
variable {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L)
end Hyp4
section S0Fam
open Formalism.BasicNotions Formalism.MainNotions NumberField
section TMod
open NumberField
end TMod
def ArithmeticConditionsOfDatum (D : D7) : Prop :=
  (∀ u, SplitsE D (D.mem u).A.T) ∧ SplitsE D (D.host.g 0) ∧ SplitsE D (D.host.g 1) ∧
  NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def ResidEv : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, 2 ≤ (Fm.D x i).host.rdE ∧ ArithmeticConditionsOfDatum (Fm.D x i)
def ResidualStandingConditions : Prop := 8 * Fm.CGam ≤ Fm.CkLow ∧ TuSize Fm ∧ ResidEv Fm
end S0Fam
section ClosedForm
structure CountingConstants where
  Cres : ℝ
  n0 : ℕ
  A : ℝ
  Cb : ℝ
  C : ℝ
  c : ℝ
  cb : ℝ
def gcOf {eps : ℝ} (Fm : FamP eps) (C0 : ℝ) : AdmissibleBoundsFromSource.GivC := ⟨C0, Fm.CYL + 1, 1 / 4, 3, 1 / 2, Fm.CTu⟩
def linkThresholds (ca : List ℝ → AdmissibleBoundsFromSource.AdmC) (c30 : List ℝ → CountingConstants) : TransportedAlt :=
  ⟨0, fun _ => 0, fun l => max (ca l).CE (ca l).CN + 1,
    fun l => max 2 (max (2 * (c30 (l.take 16)).C) (8 * l.getD 17 0))⟩
end ClosedForm
section All
variable {eps : ℝ} (Fm : FamP eps)
def gS (C0 : ℝ) (h1 : 1 ≤ C0) : UniformConstantsAndStatements.Given := ⟨C0, Fm.CYL + 1, 1 / 4, 3, 1 / 2, Fm.CTu, h1, by norm_num, by norm_num⟩
structure AllObj where
  At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)
  Gv : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Cnt.GaugeVol (Fm.D x i)
  Cw : ℝ
  Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) u u', LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' Cw
  Zl : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LocalSplitGroups.TermLocs (Fm.D x i) (At x hx i)
  cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ
  Vm : ∀ k r, ValMap k r
  Gm : HereditaryPositivity.GM
structure AllC where
  ca : AdmissibleBoundsFromSource.AdmC
  a : UniformConstantsAndStatements.AdmC
  n0 : ℕ
  Ca : ℝ
  Cq : ℝ
  C3 : ℝ
  C3' : ℝ
  C4 : ℝ
  settingGapConstant : ℝ
  Cres : ℝ
  A : ℝ
  Cb : ℝ
  C : ℝ
  c7 : ℝ
  cb7 : ℝ
  Cβ : ℝ
  Cf : ℝ
  hilbertNinetyConstant : ℝ
  CB : ℝ
  Co : ℝ
  Cd : ℝ
  Cs : ℝ
  Cg₁ : ℝ
  Cg₂ : ℝ
  cD : ℝ
  C₁ : ℝ
  CL : ℝ
  Ca1 : ℝ
  Cv : ℝ
  K1 : ℝ
  K2 : ℝ
  E₀ : ℝ
  Eg : ℝ
  E₁ : ℝ
  E₂ : ℝ
  E₃ : ℝ
  Gg : ℝ
  GI : ℝ
  K0 : ℝ
  KA : ℝ
  Bq : ℝ
  B1 : ℝ
  B2 : ℝ
  Bgf : ℝ
  Bf : ℝ
  Ss : ℝ
  C₃ : ℝ
structure AllHyp
    (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
    (Gv : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Cnt.GaugeVol (Fm.D x i)) (Cw : ℝ)
    (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) u u', LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' Cw)
    (Zl : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LocalSplitGroups.TermLocs (Fm.D x i) (At x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ) (Vm : ∀ k r, ValMap k r) (Gm : HereditaryPositivity.GM)
    (ca : AdmissibleBoundsFromSource.AdmC) (a : UniformConstantsAndStatements.AdmC) (n0 : ℕ) (Ca : ℝ) (Cq : ℝ) (C3 : ℝ) (C3' : ℝ) (C4 : ℝ) (settingGapConstant : ℝ) (Cres : ℝ)
    (A : ℝ) (Cb : ℝ) (C : ℝ) (c7 : ℝ) (cb7 : ℝ) (Cβ : ℝ) (Cf : ℝ) (hilbertNinetyConstant : ℝ) (CB : ℝ) (Co : ℝ) (Cd : ℝ) (Cs : ℝ)
    (Cg₁ : ℝ) (Cg₂ : ℝ) (cD : ℝ) (C₁ : ℝ) (CL : ℝ) (Ca1 : ℝ) (Cv : ℝ) (K1 : ℝ) (K2 : ℝ) (E₀ : ℝ) (Eg : ℝ) (E₁ : ℝ)
    (E₂ : ℝ) (E₃ : ℝ) (Gg : ℝ) (GI : ℝ) (K0 : ℝ) (KA : ℝ) (Bq : ℝ) (B1 : ℝ) (B2 : ℝ) (Bgf : ℝ) (Bf : ℝ) (Ss : ℝ)
    (C₃ : ℝ)
    (C0 : ℝ) (h1 : 1 ≤ C0) : Prop where

  hVG : ∀ k0 r, Vm (k0 + 1) r = (Gm k0 r).toValMap
  hR : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ∃ X : RowsAut, PlaceDegreeData.RowsTie (Fm.D x i) X

  hC : 0 ≤ C
  hA : 2 * (Fm.CYL + 1) ≤ A
  hca : ca.Ok (Fm.CYL + 1)
  hC1 : 0 ≤ ca.C1
  hcL : a.cL = ca.cL
  ha1 : a.Cgw = a.Cg
  ha2 : a.Cbw = a.Cb
  hCh : 0 < a.Ch
  hβ : 1 ≤ Cβ
  hCf : 0 ≤ Cf
  hK1 : 0 < K1
  hCo : 0 < Co
  hBq : 0 < Bq
  hB1 : 0 < B1
  hilbertNinetyConstant_pos : 0 < hilbertNinetyConstant
  hStdR : 16 ≤ Cβ * a.Ch

  s76 : AdmissibleBoundsFromSource.PeriodFamilyStatement Fm (gcOf Fm C0) ca
  s71a : ∀ Cg cb Cu cT CT C0 : ℝ, FrobeniusProjectedBounds.FamilyGlobalDerivation Fm At Cg cb Cu cT CT C0
  s71b : FrobeniusProjectedBounds.SecondPartFamily Fm At (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 ca.cL ca.cN ca.CN ca.CE
  s27a : LocalBesselAndTopKernel.PeriodFamilyStatement Fm At Cw Y Zl cN Vm C0 (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu Ca Cq ca.CA ca.CA' ca.Ce
  s27b : LocalBesselAndTopKernel.DeterminantValueFamily Fm C0 (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C3 ca.C1 ca.C2 C3' C4 ca.c5 ca.CA ca.ep0 ca.CV
  s27c : ∀ C0 Cg cb Cu cT CT, LocalBesselAndTopKernel.FamilyUnfoldingCount Fm C0 Cg cb Cu cT CT
  s29n : NonGenericAndKTwoTheorems.FamilyNonGenericLocalBound Fm a.CNG
  s29k : NonGenericAndKTwoTheorems.FamilyNonIdentityTermSummabilityOfAdmissible Fm At Gv
  familyGenericCountBound : UniformConstantsAndStatements.PeriodFamilyStatement Fm (gS Fm C0 h1) a ca.cN ca.CN
  familyNongenericCountBound : UniformConstantsAndStatements.DeterminantValueFamily Fm (gS Fm C0 h1) a ca.CE
  s48b : CayleySignature.DeterminantValueFamily Fm settingGapConstant
  s30 : PlaceDegreeData.KudlaFamilyStatement Fm Cres n0 A Cb C c7 cb7
  s26 : ThinScalesBound.AdmF Fm → ThinScalesBound.FamilyThinScalesBound Fm Cq
  s26b : JointEigenvalueBoundsFromAnyDatum.KudlaFamilyStatement Fm Zl cN
  s28a : VanishingOnXAndXPlusGlobal.KudlaFamilyStatement Fm
  s48 : VanishingOnXAndXPlusGluing.KudlaFamilyStatement Fm
  s28c : ∀ C1', VanishingOnXAndXPlusBranching.KudlaFamilyStatement Fm C1'
  s28b : VanishingOnXAndXPlusMass.KudlaFamilyStatement Fm
  s28d : VanishingOnXAndXPlus.KudlaFamilyStatement Fm Cw At Y ca.cL
  s28 : AuxiliaryNormPrimes.KudlaFamilyStatement Fm Cw At Y ca.cL
  s25a : ChoiceOfModulusAndDiscriminant.FamilyStatementAtConstants Fm CL Ca1
  s25 : ChoiceOfModulusAndDiscriminant.FamilyStatementAtConstants Fm CL CB
  s25b : RadialRules.FamilyStatementAtConstants Fm CL Ca1 CB Cv K1 K2
  s07c : RadialRuleConsequences.KudlaFamilyStatement Fm CB Co Cd Cv K1 K2 Cs cD C₁ Gg GI K0 KA
  s07b : HereditaryPositivity.KudlaFamilyStatement Fm Gm CB Co Cd Cv K1 K2 Cs cD C₁ 5 E₀ Eg E₁ E₂ E₃
  s07a : BlockEstimateTheorem.KudlaFamilyStatement Fm Gm 5 CB Co Cd Cv K1 K2 Cs cD C₁ Cg₁ Cg₂ E₀ Eg E₁ E₂ E₃ ca.CA ca.CA'
  s47 : ∀ Cu, ∃ Bg', ∀ Cg ≥ a.Cg, OnePlaceEstimates.FamilyStatementAtConstants Fm Gm CB Co Cd K0 KA Cg₁ Cg₂ cD C₁ 5 E₀ Eg E₁ E₂ E₃ Ss C₃ a.Ch a.Aw Cu
      Cg Bq Bg' B1 B2 a.Cb a.secondBesselConstant Bgf Bf

  pExp : PX.ExpF Fm
  pId : PX.IdCellF Fm
  p2a : PX.TwoAF Fm
  p2ag : PX.TwoAgF Fm
  familyVolumeLowerBound : PX.FamilyVanishingCondition Fm
  pG : PX.GDrF Fm At
  pIdG : PX.FamilyIdentityCondition Fm
  familyStandingLowerBound : PX.FamilyFirstSumAtLeastOne Fm
  pAbs : PX.PairAbsF Fm
  pCells : PX.CellsF Fm At
  pVol : PX.MassVolF Fm Gv
  pMain : PX.MainF Fm (gS Fm C0 h1) a.CM a.Ce
  pM : PX.ModelBasics
  pDec : PX.FamilyExpansionWithConstants Fm C0 (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu Ca
  pDens : PX.DensF Fm
  pCnt : PX.CntF Fm Zl cN
  pForm : PX.FormF Fm At Cw Y Vm C0 (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu
  pArith : PX.ArithF Fm cN C0 (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu
  familySettingGapBound : PX.FamilyFunctionalOrderWithConstant Fm settingGapConstant
  pRk : ∀ C0 Cg cb Cu cT CT, PX.RanksF Fm C0 Cg cb Cu cT CT
  familyGlobalEighth : JointEigenvalueBoundsFromAnyDatum.admF8 Fm Zl cN
  familyGlobalNinth : JointEigenvalueBoundsFromAnyDatum.admF9 Fm Zl
  pSW : ∀ Cg cb Cu cT CT C0 A, PX.SW Fm Cg cb Cu cT CT C0 A
  pForm5 : ∀ Cg cb Cu cT CT C0 A, PX.Form Fm Cg cb Cu cT CT C0 A
  pE : ∀ Cg cb Cu cT CT C0, PX.EpsT Fm Cg cb Cu cT CT C0
  pTl : ∀ Cg cb Cu cT CT C0, PX.TcritLow Fm Cg cb Cu cT CT C0
  pSum : ∀ Cg cb Cu cT CT C0 C1', PX.PTsum Fm Cg cb Cu cT CT C0 C1'
  pDl : ∀ Cg cb Cu cT CT C0 C1', PX.PTDl Fm Cg cb Cu cT CT C0 C1'
  familyHilbertNinety : ∀ Cg cb Cu cT CT C0 C1', PX.PieriNormsFamily Fm Cg cb Cu cT CT C0 C1'
  pSchur : ∀ Cg cb Cu cT CT C0 C1', PX.Schur Fm Cg cb Cu cT CT C0 C1'
  pHH : ∀ Cg cb Cu cT CT C0 A, PX.HH Fm Cg cb Cu cT CT C0 A
  pVol5 : ∀ Cg cb Cu cT CT C0 A, PX.Vol Fm Cw At Y Cg cb Cu cT CT C0 A
  pAmp : ∀ Cg cb Cu cT CT C0 C1', ∃ Ca5, 0 ≤ Ca5 ∧ PX.AmpBessel Fm Cg cb Cu cT CT C0 C1' Ca5
  pFr : PX.Frames Fm a.Ch Cf
  pStd : ∀ Cg cb Cu cT CT C0, PX.StdHypS Fm Cg cb Cu cT CT C0 a.Ch Cβ
  pTF : ∀ Cg cb Cu cT CT C0, PX.TFrame Fm Cg cb Cu cT CT C0
  pMom : PX.Mom Fm
  pSH : PX.SHaar Fm
  pRg : ∀ Cg cb Cu cT CT C0, PX.Range Fm Cg cb Cu cT CT C0 a.Cg Bq B1
  pStep : ∀ Cg cb Cu cT CT C0 C1', PX.DegSteps Fm Cg cb Cu cT CT C0 C1'
  pProd : ∀ Cg cb Cu cT CT C0, PX.PieriProductBound Fm Cg cb Cu cT CT C0 hilbertNinetyConstant
  pBL : PX.lemmaB CL
  permutedRowProductSplitSum : PX.S1 CB Co Cd Cs Cg₁ Cg₂
  pd : ∀ x (i : Fm.Ix x), PX.decay (Fm.D x i) cD C₁
  pp : ∀ x (i : Fm.Ix x), PX.topPos (Fm.D x i) Gm 5 E₀ Eg
  pw : ∀ x (i : Fm.Ix x), PX.topWave (Fm.D x i) Gm 5 E₀ Eg
  pl : ∀ x (i : Fm.Ix x), PX.lowPos (Fm.D x i) 5 E₀ Eg
  p71 : ∀ x (i : Fm.Ix x), PX.LettersOnCells (Fm.D x i) CB
  psg : ∀ x (i : Fm.Ix x), PX.shortGrids (Fm.D x i) Gm CB Ss C₃
  p3d : ∀ Cg ≥ a.Cg, ∀ x (i : Fm.Ix x), PX.s3d0 (Fm.D x i) a.Ch Cg Bq

  familyWeylLawBound : AdmissibleBoundsFromSource.FamilyWeylDimension Fm (gcOf Fm C0)
  familySchurOrthogonality : LocalBesselAndTopKernel.UnfoldingCount Fm
  lWitt : LocalBesselAndTopKernel.FamilySpectralWeights
  familyMassFirstBound : LocalBesselAndTopKernel.FamilyMultiplicityOneHypothesis Fm
  weylLawBound : LocalBesselAndTopKernel.FirstSizeStatement
  lDTau : LocalBesselAndTopKernel.FamilyMassTheoremTwo
  lDS : LocalBesselAndTopKernel.FamilyDecompositionSumHypothesis Fm C0 (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu
  schurLemma : NonGenericAndKTwoTheorems.adm7
  lMink : NonGenericAndKTwoTheorems.adm11
  familySchurSetting : CayleySignature.admF6 Fm
  l26 : ThinScalesBound.AdmF Fm
  familyGlobalSixth : JointEigenvalueBoundsFromAnyDatum.admF6 Fm
  familyGlobalSeventh : JointEigenvalueBoundsFromAnyDatum.admF7 Fm
  l30 : PlaceDegreeData.AdmF Fm Cres
  familyMassSecondBound : AuxiliaryNormPrimes.BesselFormLine Fm
  lmult : AuxiliaryNormPrimes.UnitaryBranchingMultiplicityOne
  lhad : AuxiliaryNormPrimes.HadamardDeterminantInequality
  ltr : AuxiliaryNormPrimes.BanaszczykTransferenceBound
  lmk : AuxiliaryNormPrimes.MinkowskiFiniteSubgroupOrder
  lWeylU : ∀ Cg cb Cu cT CT C0, VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0
  familyWeylBound : VanishingOnXAndXPlusBranching.FamilyTwelfthHypothesis Fm
  lGlue : VanishingOnXAndXPlusGlobal.admF1 Fm
  lKron : VanishingOnXAndXPlusGlobal.admF3 Fm
  literatureStatementsS1 : PX.ClassicalAnalysisAndRepresentationTheorems

  iRes : ResidEv Fm
  familyMassIdentity : AdmissibleBoundsFromSource.FamilyTwelfthHypothesis
  familyMassRatio : LocalBesselAndTopKernel.SecondSizeStatement Fm
  familyMassSecondLine : LocalBesselAndTopKernel.BesselFormLine Fm
  familyTheoremThreeBound : LocalBesselAndTopKernel.FamilyThirdTheoremHypothesis Fm C3
  iM1' : NonGenericAndKTwoTheorems.FamilyMassFirstHypothesis Fm
  iM2' : NonGenericAndKTwoTheorems.FamilyMassSecondHypothesis Fm
  iSW : LocalBesselAndTopKernel.LocalGenericDensity Fm
  iM1'' : AuxiliaryNormPrimes.SecondSizeStatement Fm
  iMV : AuxiliaryNormPrimes.FamilyGaugeMassVolumes Fm
  familyMassExponential : NonGenericAndKTwoTheorems.FamilyMassLatticeBound Fm
structure AllLarge (ca : AdmissibleBoundsFromSource.AdmC) (C settingGapConstant : ℝ) : Prop where
  hCl : 2 < sCl Fm
  hCl3 : 2 * C ≤ sCl Fm
  h48C : settingGapConstant ≤ sCl Fm
  hC' : 1 ≤ sC' Fm
  hGam : max ca.CE ca.CN + 1 ≤ Fm.CGam
  hk8 : 8 * Fm.CGam ≤ Fm.CkLow
end All
section AllClosed
def allThresholds (K : List ℝ → AllC) : TransportedAlt :=
  ⟨0, fun _ => 0, fun l => max (K l).ca.CE (K l).ca.CN + 1,
    fun l => max 3 (max (2 * (K (l.take 16)).C) (max (K (l.take 16)).settingGapConstant (8 * l.getD 17 0)))⟩
end AllClosed
section FromGL
open Ideal NumberField Formalism.MainNotions.GlobalTheoryTheory
end FromGL
end Formalism.MainNotions.S
end


