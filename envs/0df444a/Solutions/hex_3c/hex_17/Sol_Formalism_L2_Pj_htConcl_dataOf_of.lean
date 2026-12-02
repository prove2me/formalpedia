-- Prove2me | solution 1 for Formalism.L2.Pj.htConcl_dataOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:29:47.441042+00:00
-- url     : https://prove2.me/submissions/cf5c3d3d-75d4-4d14-991b-7ed219a48bf7

import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_53.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtMain
import Definitions.hex_6e.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR1ValuedPoints
import Definitions.hex_03.hex_9c.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeightF1OfData
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_06.hex_56.Def_Formalism_LocalToGlobal_ProjectiveLattices_LawA13OfContinuous
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_c4.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_KapTrdegPf
import Definitions.hex_9f.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_e8.hex_76.Def_ReciprocityTheory_SemistableReduction_LatAll
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Theorems.hex_08.hex_91.Thm_Formalism_L2_Pj_htConcl_dataOf
import Theorems.hex_e7.hex_34.Thm_Formalism_L2_Pj_fnFG_of
import Theorems.hex_22.hex_48.Thm_Formalism_L2_Pj_fnTrdeg_of
import Theorems.hex_6c.hex_6c.Thm_Formalism_L2_Pj_height_F1_of_data
import Theorems.hex_64.hex_d3.Thm_Formalism_L2_Pj_htLAM_of
import Theorems.hex_0e.hex_f8.Thm_Formalism_L2_Pj_htSup_of
import Theorems.hex_95.hex_7b.Thm_Formalism_L2_Pj_kapFG_pf
import Theorems.hex_8f.hex_92.Thm_Formalism_L2_Pj_lawA13_of_data
import Theorems.hex_2c.hex_2b.Thm_Formalism_L2_Pj_lawA2_of_data
import Theorems.hex_10.hex_ee.Thm_Formalism_L2_Pj_nrmContOff_of
import Theorems.hex_cd.hex_f8.Thm_P2M_Formalism_L2_Pj_abelian__lamw_link_4c11bc7e66ec
import Theorems.hex_4c.hex_fe.Thm_P2M_Formalism_L2_Pj_lawA3__dataOf_1294e1097a3f
import Theorems.hex_4a.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_siegelSpaceAlgebra_holds
import Theorems.hex_a2.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_genericSection_of_axioms
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_37.hex_f8.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_lemmaH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [Fintype (Comp Xo c)]
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {Tc : Core D}
namespace Formalism.L2.Pj
theorem _root_.solution (hL : LawsCore Tc) (j : ℕ) [Fintype (Comp (Tc.Q.Xo j) Tc.Q.c)]
    [Nonempty (HeightOneSpectrum (𝓞 Tc.Q.c.F))] (h : GenFrEx (Tc.Q.Xo j) Tc.Q.c)
    (δ : ∀ Z : Comp (Tc.Q.Xo j) Tc.Q.c, AddValuation (Om Z) (WithTop ℤ) → Ix (Tc.Q.Dw j) → ℤ)
    (fn : ∀ σ : Tc.Q.c.F →+* ℂ, FrPt (Tc.Q.Xo j) Tc.Q.c (CAt σ) → Ix (Tc.Q.Dw j) → ℝ)
    (yP : ∀ Z : Comp (Tc.Q.Xo j) Tc.Q.c, ∀ P : Om Z →+* ℂ, FrPt (Tc.Q.Xo j) Tc.Q.c (CAt (sgOf P)))
    (d N T i g0 : ℕ) (cc : ℝ) (uL uF uka ude uet uta1 uta2 : WtR D.host.E)
    (wR : Fin (N + 1) → Tc.R j) (jc : Comp (Tc.Q.Xo j) Tc.Q.c → Fin (N + 1))
    (np : ℕ) (thpR : Fin np → Tc.R j) (n0 : ℕ) (th0R : Fin n0 → Tc.R j) (uF0 : WtR D.host.E)
    (nk : ℕ) (thkR : Fin nk → Tc.R j) (MR : Set (Tc.R j)) (etR ta1R ta2R : Tc.R j)
    (nu : HeightOneSpectrum (𝓞 Tc.Q.c.F) → ℝ)
    (ip : (Tc.Q.c.F →+* ℂ) → (∀ Z : Comp (Tc.Q.Xo j) Tc.Q.c, AC Z) → (∀ Z : Comp (Tc.Q.Xo j) Tc.Q.c, AC Z) → ℂ)
    (wsize : WTZ D.host.E → ℝ) (DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r : ℝ)
    (C : ((D.host.E →+* ℂ) × ℕ → ℕ) → ℕ → Submodule Tc.Q.c.F (Tc.R j))
    (cls : ∀ (T : CDVR) (ι : Tc.Q.c.F →+* T.Fr), IntFr (Tc.Q.Xo j) Tc.Q.c T ι → Prop) (PY : HeightOneSpectrum (𝓞 Tc.Q.c.F) → Type)
    (lies : ∀ la (T : CDVR) (ι : Tc.Q.c.F →+* T.Fr), IntFr (Tc.Q.Xo j) Tc.Q.c T ι → PY la → Prop)
    {rU : ℕ} (U : ∀ σ : Tc.Q.c.F →+* ℂ, Unf (Tc.Q.Xo j) Tc.Q.c σ rU)
    (nuA : HeightOneSpectrum (𝓞 Tc.Q.c.F) → ℝ) (large₂ : SizeData₂ D) (CL AL : ℝ) (ka : WeightFamilies.Wt D j)
    (mx : (Tc.Q.c.F →+* ℂ) → ℝ)

    (hne : CompNe (Tc.Q.Xo j) Tc.Q.c) (hac : FnAlgClosed (Tc.Q.Xo j) Tc.Q.c)
    (hwb : ∀ Z, evC h Z (wR (jc Z)) ≠ 0) (hetN : NZAt h etR) (hta1N : NZAt h ta1R) (hta2N : NZAt h ta2R)
    (hfn : FnNe (Tc.Q.Xo j) Tc.Q.c fn) (hconj : FnConj (Tc.Q.Xo j) Tc.Q.c fn yP)
    (hbdd : LawBdd (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR
      jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r))
    (ha1 : A1Bigness (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR
      jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r))
    (sel : Fin (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc
      np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r).del → Fin np)
    (ha4 : A4Selection (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR
      jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r) sel)
    (hT : OrdTie h δ cls PY lies) (hTQ : OrdTieQ h δ) (hTQZ : OrdTieQZ h δ)

    (hktr : KapTrdeg (Tc.Q.Xo j) Tc.Q.c d)
    (hD : DivFin (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR
      jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r))
    (hF : FrShFin (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR
      jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r) δ)
    (hst : STLoc h (d + Nat.card (FlagVar (Tc.Q.Dw j))) N uL wR jc) (hna : NrmAlong fn yP)
    (hR1 : RegularityR1ValuedPoints (Tc.Q.Xo j) Tc.Q.c C cls PY lies) (hR1Q : RegularityR1Quotient (Tc.Q.Xo j) Tc.Q.c C)
    (hwS : ∀ k, wR k ∈ sec (Tc.Q.Xo j) Tc.Q.c uL.1 uL.2) (hwC : ∀ k, wR k ∈ C uL.1 uL.2) (hwI : ∀ k, IntAlg (wR k))
    (hpS : ∀ k, thpR k ∈ sec (Tc.Q.Xo j) Tc.Q.c uF.1 uF.2) (hpC : ∀ k, thpR k ∈ C uF.1 uF.2) (hpI : ∀ k, IntAlg (thpR k))
    (heS : etR ∈ sec (Tc.Q.Xo j) Tc.Q.c uet.1 uet.2) (heC : etR ∈ C uet.1 uet.2) (heI : IntAlg etR)
    (h1S : ta1R ∈ sec (Tc.Q.Xo j) Tc.Q.c uta1.1 uta1.2) (h1C : ta1R ∈ C uta1.1 uta1.2) (h1I : IntAlg ta1R)
    (h2S : ta2R ∈ sec (Tc.Q.Xo j) Tc.Q.c uta2.1 uta2.2) (h2C : ta2R ∈ C uta2.1 uta2.2) (h2I : IntAlg ta2R)

    (hreg : regular₂ (Tc.Q.Xo j) Tc.Q.c U) (hdL : Dom uL.1 uL.2) (hdE : Dom uet.1 uet.2)
    (hws : ∀ k, wR k ∈ cusp (Tc.Q.Xo j) Tc.Q.c U uL.1 uL.2) (hetc : etR ∈ cusp (Tc.Q.Xo j) Tc.Q.c U uet.1 uet.2)
    (hnzc : NoCommonZero (Tc.Q.Xo j) Tc.Q.c wR)
    (halg : ∀ la, ∀ v ∈ valSet (Tc.Q.Xo j) Tc.Q.c (algCls (Tc.Q.Xo j) Tc.Q.c) la, 0 ≤ v etR ∧
      (v etR ≠ ⊤ → (⨅ k, v (wR k)) ≤ (nuA la : EReal) + ((cc / (2 * i) : ℝ) : EReal) * v etR))

    (hgt : GenFromTest (Tc.Q.Xo j) Tc.Q.c h)
    (hka : wtZ (wtA ka) ka.n = (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet
      uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive
      tableLineDegreeTwo Prw PO f r).n96 • wtZ uL.1 uL.2)
    (hj : InR D j) (hKey : KeyCore)
    (Xx : (Tc.U j Tc.σ₀).Comp → DataX D.host.E D.R.r) (hX : ∀ k, (Xx k).toData = (Tc.U j Tc.σ₀).X k)
    (M wf : ℝ) (hM : 0 < M)
    (hwf : ∀ k, (∑ τ, ((Tc.U j Tc.σ₀).X k).spread (laU (Tc.U j Tc.σ₀) (wtA ka) ka.n k) τ) ≤ wf) (hwf1 : 1 ≤ wf)
    (hr : 0 < D.R.r)
    (htr : ∀ k, ∀ v ∈ (Xx k).L', herm ((Tc.U j Tc.σ₀).X k).Gm v v = 0 → ∀ b : D.host.E,
      ReciprocityTheory.ChartRestriction.G.FD.cc b = b → IsIntegral ℤ b →
      ∃ γ ∈ ((Tc.U j Tc.σ₀).X k).Γ, ((Tc.U j Tc.σ₀).X k).χ (laU (Tc.U j Tc.σ₀) (wtA ka) ka.n k) γ = 1 ∧
        ∀ τ : ((Tc.U j Tc.σ₀).X k).Ψ, (γ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E).map τ.1 =
          ((Tc.U j Tc.σ₀).X k).flowMat v τ ((M : ℂ) * τ.1 b))
    (hAA : ∀ k, ∀ a ∈ D.host.AA, ∀ v ∈ (Xx k).L', a • v ∈ (Xx k).Λ)
    (aMax : ℕ) (hPt : ∀ La, LamPtSt Tc j La) (hDeg : LamDegSt Tc.Q.H large₂.logOm) (hInd : LamIndSt)
    (hTie : ∀ k, LamTieSt Tc hL j ka (laOf Xx M wf k) aMax) (hLa1 : ∀ k, 1 ≤ laOf Xx M wf k)
    (hroom : ∀ k, ∀ s : ℕ, s ≤ aMax →
      (pDeg large₂.logOm + (1 / 2) * Real.log (laOf Xx M wf k)) *
          ((s : ℝ) + ((D.R.f * ((Tc.Q.Dw j).p + (Tc.Q.Dw j).q) : ℕ) : ℝ) * ka.n) +
        (s : ℝ) * Real.log ((D.R.r : ℝ) * laOf Xx M wf k) ≤
      WeightFamilies.PP0v D large₂ CL AL * (1 + Real.log ka.size) * ka.size)
    (hprod : ProdInLat hL j ka wR (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude
      uet uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet
      tableLineDegreeFive tableLineDegreeTwo Prw PO f r).n96)
    (hsupL : SupPTGe hL j h fn yP ka)
    (wL : WeightFamilies.Wt D j) (huL : uL = (wtA wL, wL.n)) (hwsz : wsize (wtZ uL.1 uL.2) = wL.size)
    (hlc : LamConst j large₂ CL AL ka PP0' (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka
      ude uet uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4
      Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r).n96 wL.size)

    (hcx : ValAtCx h yP)
    (hwB : ∀ k, SupBdd (Tc.Q.Xo j) Tc.Q.c fn uL.1 uL.2 (wR k)) (hwN : ∀ k, NZSome h (wR k))
    (hpB : ∀ k, SupBdd (Tc.Q.Xo j) Tc.Q.c fn uF.1 uF.2 (thpR k)) (hpN : ∀ k, NZSome h (thpR k))
    (h1B : SupBdd (Tc.Q.Xo j) Tc.Q.c fn uta1.1 uta1.2 ta1R) (h1N : NZSome h ta1R)
    (h2B : SupBdd (Tc.Q.Xo j) Tc.Q.c fn uta2.1 uta2.2 ta2R) (h2N : NZSome h ta2R)
    (hmx : ∀ σ k, Real.log (supR (Tc.Q.Xo j) Tc.Q.c fn σ uL.1 uL.2 (wR k)) ≤ mx σ)
    (hmxm : meanK mx ≤ Gc * wsize (wtZ uL.1 uL.2))
    (hth : ∀ k, meanK (fun σ => Real.log (supR (Tc.Q.Xo j) Tc.Q.c fn σ uF.1 uF.2 (thpR k))) ≤ Gc * wsize (wtZ uF.1 uF.2))
    (hsa1 : meanK (fun σ => Real.log (supR (Tc.Q.Xo j) Tc.Q.c fn σ uta1.1 uta1.2 ta1R)) ≤
      2 * PI4 * (((d + Nat.card (FlagVar (Tc.Q.Dw j))) : ℕ) : ℝ) * wsize (wtZ uL.1 uL.2))
    (hsa2 : meanK (fun σ => Real.log (supR (Tc.Q.Xo j) Tc.Q.c fn σ uta2.1 uta2.2 ta2R)) ≤
      PI4 * (((d + Nat.card (FlagVar (Tc.Q.Dw j))) : ℕ) : ℝ) * wsize (wtZ uL.1 uL.2))

    (huet : wtZ uet.1 uet.2 = (i * g0) • wtZ ude.1 ude.2)
    (huta1 : wtZ uta1.1 uta1.2 = (2 : ℕ) • (wtZ uL.1 uL.2 - wtZ ude.1 ude.2))
    (huta2 : wtZ uta2.1 uta2.2 = ((d + Nat.card (FlagVar (Tc.Q.Dw j))) + 4 : ℕ) • wtZ uL.1 uL.2 - wtZ uF.1 uF.2) (hcc : 0 ≤ cc)
    (hnum : NumOK (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR
      jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r))

    (hH1 : (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np
      thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r).FinitePlaceHyp)
    (hI2et : (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np
      thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r).HeightIntegralEstimateTrivialPlace)
    (hI2be : (dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np
      thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f
      r).HeightIntegralBoundEstimate) :
    Formalism.MainNotions.Gaps.HeightData.HtConcl ((dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet
      uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive
      tableLineDegreeTwo Prw PO f r).htOf (axHOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1
      uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo
      Prw PO f r hne (fnFG_of (Tc.Q.Xo j) Tc.Q.c (kapFG_pf (Tc.Q.Xo j) Tc.Q.c)) (fnTrdeg_of (Tc.Q.Xo j) Tc.Q.c d hktr) hac hwb hetN hta1N
      hta2N huet huta1 huta2 hfn hconj hbdd ha1 (lawA2_of_data (h := h) (δ := δ) (C := C) (cls := cls) (PY := PY) (lies
      := lies) (fn := fn) (yP := yP) (Dd := (d + Nat.card (FlagVar (Tc.Q.Dw j)))) (N := N) (T := T) (i := i) (g0 :=
      g0) (cc := cc) (uL := uL) (uF := uF) (uka := uka) (ude := ude) (uet := uet) (uta1 := uta1) (uta2 := uta2) (wR
      := wR) (jc := jc) (np := np) (thpR := thpR) (n0 := n0) (th0R := th0R) (uF0 := uF0) (nk := nk) (thkR := thkR)
      (MR := MR) (etR := etR) (ta1R := ta1R) (ta2R := ta2R) (nu := nu) (ip := ip) (wsize := wsize) (DF := DF) (PN :=
      PN) (PQ := PQ) (tableDegreeThreeBase := tableDegreeThreeBase) (PP0' := PP0') (Pd := Pd) (Gc := Gc) (PI4 := PI4) (Pet := Pet) (tableLineDegreeFive := tableLineDegreeFive) (tableLineDegreeTwo
      := tableLineDegreeTwo) (Prw := Prw) (PO := PO) (f := f) (r := r) (hT := hT) (hTQ := hTQ) (hR1 := hR1) (hR1Q := hR1Q) (hwS :=
      hwS) (hwC := hwC) (hwI := hwI) (hpS := hpS) (hpC := hpC) (hpI := hpI) (heS := heS) (heC := heC) (heI := heI)
      (h1S := h1S) (h1C := h1C) (h1I := h1I) (h2S := h2S) (h2C := h2C) (h2I := h2I) (huet := huet) (huta1 := huta1)
      (huta2 := huta2) (heN := hetN) (h1N := hta1N) (h2N := hta2N)) (lawA3'_dataOf (h := h) (hD := hD) (hF := hF))
      sel ha4 hnum (lawA13_of_data h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1
      uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo
      Prw PO f r (nrmContOff_of h fn yP _ N uL wR jc hst hna hfn (fnTrdeg_of (Tc.Q.Xo j) Tc.Q.c d hktr) (fnFG_of (Tc.Q.Xo j) Tc.Q.c (kapFG_pf (Tc.Q.Xo j) Tc.Q.c)) hwb))) ((dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1
      uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo
      Prw PO f r).genericSection_of_axioms (axHOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1
      uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo
      Prw PO f r hne (fnFG_of (Tc.Q.Xo j) Tc.Q.c (kapFG_pf (Tc.Q.Xo j) Tc.Q.c)) (fnTrdeg_of (Tc.Q.Xo j) Tc.Q.c d hktr) hac hwb hetN hta1N
      hta2N huet huta1 huta2 hfn hconj hbdd ha1 (lawA2_of_data (h := h) (δ := δ) (C := C) (cls := cls) (PY := PY) (lies
      := lies) (fn := fn) (yP := yP) (Dd := (d + Nat.card (FlagVar (Tc.Q.Dw j)))) (N := N) (T := T) (i := i) (g0 :=
      g0) (cc := cc) (uL := uL) (uF := uF) (uka := uka) (ude := ude) (uet := uet) (uta1 := uta1) (uta2 := uta2) (wR
      := wR) (jc := jc) (np := np) (thpR := thpR) (n0 := n0) (th0R := th0R) (uF0 := uF0) (nk := nk) (thkR := thkR)
      (MR := MR) (etR := etR) (ta1R := ta1R) (ta2R := ta2R) (nu := nu) (ip := ip) (wsize := wsize) (DF := DF) (PN :=
      PN) (PQ := PQ) (tableDegreeThreeBase := tableDegreeThreeBase) (PP0' := PP0') (Pd := Pd) (Gc := Gc) (PI4 := PI4) (Pet := Pet) (tableLineDegreeFive := tableLineDegreeFive) (tableLineDegreeTwo
      := tableLineDegreeTwo) (Prw := Prw) (PO := PO) (f := f) (r := r) (hT := hT) (hTQ := hTQ) (hR1 := hR1) (hR1Q := hR1Q) (hwS :=
      hwS) (hwC := hwC) (hwI := hwI) (hpS := hpS) (hpC := hpC) (hpI := hpI) (heS := heS) (heC := heC) (heI := heI)
      (h1S := h1S) (h1C := h1C) (h1I := h1I) (h2S := h2S) (h2C := h2C) (h2I := h2I) (huet := huet) (huta1 := huta1)
      (huta2 := huta2) (heN := hetN) (h1N := hta1N) (h2N := hta2N)) (lawA3'_dataOf (h := h) (hD := hD) (hF := hF))
      sel ha4 hnum (lawA13_of_data h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1
      uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo
      Prw PO f r (nrmContOff_of h fn yP _ N uL wR jc hst hna hfn (fnTrdeg_of (Tc.Q.Xo j) Tc.Q.c d hktr) (fnFG_of (Tc.Q.Xo j) Tc.Q.c (kapFG_pf (Tc.Q.Xo j) Tc.Q.c)) hwb))))) :=
  htConcl_dataOf h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np
    thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r hne
    (fnFG_of (Tc.Q.Xo j) Tc.Q.c (kapFG_pf (Tc.Q.Xo j) Tc.Q.c)) (fnTrdeg_of (Tc.Q.Xo j) Tc.Q.c d hktr) hac hwb hetN hta1N hta2N huet huta1
    huta2 hfn hconj hbdd ha1 (lawA2_of_data (h := h) (δ := δ) (C := C) (cls := cls) (PY := PY) (lies := lies) (fn := fn)
    (yP := yP) (Dd := (d + Nat.card (FlagVar (Tc.Q.Dw j)))) (N := N) (T := T) (i := i) (g0 := g0) (cc := cc) (uL :=
    uL) (uF := uF) (uka := uka) (ude := ude) (uet := uet) (uta1 := uta1) (uta2 := uta2) (wR := wR) (jc := jc) (np :=
    np) (thpR := thpR) (n0 := n0) (th0R := th0R) (uF0 := uF0) (nk := nk) (thkR := thkR) (MR := MR) (etR := etR)
    (ta1R := ta1R) (ta2R := ta2R) (nu := nu) (ip := ip) (wsize := wsize) (DF := DF) (PN := PN) (PQ := PQ) (tableDegreeThreeBase :=
    tableDegreeThreeBase) (PP0' := PP0') (Pd := Pd) (Gc := Gc) (PI4 := PI4) (Pet := Pet) (tableLineDegreeFive := tableLineDegreeFive) (tableLineDegreeTwo := tableLineDegreeTwo) (Prw := Prw) (PO
    := PO) (f := f) (r := r) (hT := hT) (hTQ := hTQ) (hR1 := hR1) (hR1Q := hR1Q) (hwS := hwS) (hwC := hwC) (hwI :=
    hwI) (hpS := hpS) (hpC := hpC) (hpI := hpI) (heS := heS) (heC := heC) (heI := heI) (h1S := h1S) (h1C := h1C)
    (h1I := h1I) (h2S := h2S) (h2C := h2C) (h2I := h2I) (huet := huet) (huta1 := huta1) (huta2 := huta2) (heN :=
    hetN) (h1N := hta1N) (h2N := hta2N)) (lawA3'_dataOf (h := h) (hD := hD) (hF := hF)) sel ha4 hnum (lawA13_of_data
    h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np thpR n0 th0R uF0
    nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r (nrmContOff_of h fn yP _ N uL wR jc hst hna hfn (fnTrdeg_of (Tc.Q.Xo j) Tc.Q.c d hktr) (fnFG_of (Tc.Q.Xo j) Tc.Q.c (kapFG_pf (Tc.Q.Xo j) Tc.Q.c)) hwb)) hH1 (height_F1_of_data h δ
    fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np thpR n0 th0R uF0 nk
    thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r U hreg hTQZ hdL hdE hws
    hetc hnzc hetN huet hcc nuA halg) (htLAM_of hL j h δ fn yP (d + Nat.card (FlagVar (Tc.Q.Dw j))) N T i g0 cc uL
    uF uka ude uet uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc
    PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r large₂ CL AL ka hgt hka
    (abelian₂.lamw_link Tc hL large₂ j hj ka CL AL siegelSpaceAlgebra_holds hKey ReciprocityTheory.MultiplicativeHeights.Closed.lemmaH Xx hX M wf hM hwf hwf1 hr htr hAA aMax hPt hDeg hInd hTie hLa1 hroom) hprod
    hsupL (by rw [hwsz]; exact hlc)) (htSup_of h δ fn yP (d + Nat.card (FlagVar
    (Tc.Q.Dw j))) N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip
    wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r hfn (fnFG_of (Tc.Q.Xo j) Tc.Q.c (kapFG_pf (Tc.Q.Xo j) Tc.Q.c)) hcx huta1 huta2
    hwS hwB hwN hpS hpB hpN h1S h1B h1N h2S h2B h2N mx hmx hmxm hth hsa1 hsa2) hI2et hI2be
end Formalism.L2.Pj
