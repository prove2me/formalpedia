-- Prove2me | Definitions.hex_ab.hex_db.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_FormsAtZero
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_FormsAtZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:40:04.7152+00:00
-- url     : https://prove2.me/theorems/abdb1444-b23d-520b-b626-35674b940cff
-- title:
--   Forms At Zero
-- statement:
--   Definitions and structural lemmas for Forms At Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/FormsAtZero.lean

import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_87.hex_c2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RealPack
import Definitions.hex_8e.hex_4b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_STiesR
import Definitions.hex_9c.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IndefRRealT
import Definitions.hex_28.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesFixedValues
import Definitions.hex_f5.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesKernelFrame
import Definitions.hex_87.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LayerTwoFamilyClass
import Definitions.hex_88.hex_25.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IndefRRealPins
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_79.hex_9a.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_per
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MiTop
section Alg
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
  {fc : DefSub A → DefFace Bs}
end Alg
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX} (W : _root_.GlobalTheory.MiS.RealPackAlt ex)
abbrev rJ_z : Set (GA D (D.sp.Y 0)) :=
  levS (Yc D 0) (W.Q.Rl.βY 0) (W.Q.Rl.dat0 (W.Q.Rl.toRealDat.levR W.Q.F.lv2 true))
abbrev realCharacter : GA D (D.sp.Y 0) → ℂ :=
  Formalism.IndefR.Lev.levChi (Yc D 0) (W.Q.Rl.βY 0) (W.Q.Rl.dat0 (W.Q.Rl.toRealDat.levR W.Q.F.lv2 true))
abbrev BaseRowSpace : Submodule ℂ (SmT (W.Q.Rl.MY 0) →ₗ[ℂ] (GA D (Yc D 0) → ℂ)) := MultT W.Q.Rl.θ (W.Q.Rl.MY 0) (_root_.GlobalTheory.MiTop.rJ_z W) (_root_.GlobalTheory.MiTop.realCharacter W)
def rowFormOfVector (e : W.Q.Rl.HE.H) : SmT (W.Q.Rl.MY 0) →ₗ[ℂ] (GA D (Yc D 0) → ℂ) := PiTensorProduct.lift (W.Q.Rl.HE.e e)
def rowFormOfTuple (t : W.P.T) (F : Fin ((W.Q.F.fc (_root_.GlobalTheory.MiS.packageCoefficientSpace W).zs).Df1.nV t) → D.what₂.LL) :
    SmT (W.Q.Rl.MY 0) →ₗ[ℂ] (GA D (Yc D 0) → ℂ) :=
  _root_.GlobalTheory.MiTop.rowFormOfVector W (W.Q.Rl.Th t (W.Q.Rl.jX t (W.Q.F.eV (_root_.GlobalTheory.MiS.packageCoefficientSpace W).zs t F)))
abbrev formsAtZero (u : D.what₂.Word) : Formalism.L2.Forms.Forms0 D u := (W.R.T.cols.forms u).to0
structure BottomData (u : D.what₂.Word) where
  B : SBes W.S.X W.Q.instEq u W.Q.Rl.ψ (D.sp.X 0)
  b : GA D (D.sp.Y 0)
  a₀ : GA D (D.sp.X 0)
  a : GA D (D.sp.X 0)
  k : GA D (D.sp.Y 0)
variable {W}
structure BottomData.Pin {u : D.what₂.Word} (d : _root_.GlobalTheory.MiTop.BottomData W u) (z : GA D (D.sp.Y 0)) : Prop where
  adapted : d.B.Adapted (W.S.tr u).wt
  h0 : IsTransportAdelicCorrection (W.S.tr u) d.a₀
  fin : d.a ∈ GfC (D.sp.X 0)
  cen : d.a ∈ Subgroup.center (GA D (D.sp.X 0))
  lev : d.k ∈ _root_.GlobalTheory.MiTop.rJ_z W
  eq : embA d.B.d d.B.o (d.a₀ * d.a) * d.b =
    (iotaX W.S.X W.Q.instEq).symm (1, W.S.X.xu u) * (z * (show GA D (D.sp.Y 0) from W.Q.tS) * d.k)
def BottomData.per {u : D.what₂.Word} (d : _root_.GlobalTheory.MiTop.BottomData W u) (φ : D.what₂.Mu u)
    (T : SmT (W.Q.Rl.MY 0) →ₗ[ℂ] (GA D (Yc D 0) → ℂ)) (y : (D.mem u).C.Y 0) (v : SmT (W.Q.Rl.MY 0)) : ℂ :=
  d.B.lev.per W.Q.Rl.ψ ((chart0 (_root_.GlobalTheory.MiTop.formsAtZero W u)).rd W.Q.Rl.θ (D.eMu u φ).1 y) (rTrans d.b (T v))
def BottomData.Rel {u : D.what₂.Word} (d : _root_.GlobalTheory.MiTop.BottomData W u) (U : D.what₂.Mu u →ₗ[ℂ] D.what₂.Mu u) (c : W.P.T → ℂ) : Prop :=
  ∀ T ∈ _root_.GlobalTheory.MiTop.BaseRowSpace W, ∃ p : D.what₂.Mu u → ℂ, ∀ (φ₀ φ : D.what₂.Mu u) (t : W.P.T)
    (F : Fin ((W.P.A3.side3 W.P.Ps W.P.ψs W.P.Zs).nV t) → D.what₂.LL)
    (F' : Fin ((W.Q.F.fc (_root_.GlobalTheory.MiS.packageCoefficientSpace W).zs).Df1.nV t) → D.what₂.LL), HEq F F' → ∀ α α' : ℂ,
    α * p φ₀ + α' * (c t * D.what₂.perCol u (W.P.I.tup t) φ (W.P.I.jA t ((rV0 D W.P.A3.A W.P.Ps W.P.ψs t).mulVec F))) = 0 →
      ∀ y v, α * d.per (U φ₀) T y v + α' * d.per (U φ) (_root_.GlobalTheory.MiTop.rowFormOfTuple W t F') y v = 0
variable (W)
def UnitCoefficients (c : W.P.T → ℂ) : Prop :=
  (∀ t, c t ≠ 0) ∧ ∀ w (k : D.what₂.LL), D.what₂.embLL k = c (W.Q.Rl.mu w) / c W.P.A3.A.μ0 → vw w k = 0
def JointCondition : Prop :=
  ∃ z ∈ GfC (D.sp.Y 0), z ∈ Subgroup.center (GA D (D.sp.Y 0)) ∧ ∀ u, ∃ (d : _root_.GlobalTheory.MiTop.BottomData W u) (U : D.what₂.Mu u →ₗ[ℂ] D.what₂.Mu u) (r : ℝ)
    (c : W.P.T → ℂ), d.Pin z ∧ 0 < r ∧ (∀ φ, ‖U φ‖ = r * ‖φ‖) ∧ _root_.GlobalTheory.MiTop.UnitCoefficients W c ∧ d.Rel U c
def IsPairing' (u : D.what₂.Word) (t : GA D (D.sp.Y 0)) (f : GA D (D.sp.Y 0) → ℂ) (T : Cu W.S.X u W.S.Y.hK) (b : ℂ) : Prop :=
  ∃ φ : L2X W.S.X, (φ : W.S.X.B.I.GA → ℂ) =ᵐ[muX W.S.X] evS W.S.X W.Q.instEq t f ∧
    b = ⟪star φ, PuFun W.S.X u W.S.Y.hK (W.S.Y.Dt u) T⟫_ℂ
structure BottomHypotheses : Prop where
  hyp : _root_.GlobalTheory.MiS.HypothesisAtPackage W
  pins : _root_.Formalism.IndefR.IndefiniteRealisationNormalisation W.Q
  see : _root_.Formalism.IndefR.IndefiniteRealisationExtends W.Q
  used : ∀ t : W.P.T, Formalism.IndefR.RecTie.Used0 D (W.P.I.tup t)
  idE : GlobalTheory.Core.Mi.IdE W.S.X
  gap : GlobalTheory.Count.GapGe W.S.X.B (100 * (D.R.r : ℝ) ^ 4)
  fin : Formalism.L2.SG.PackageTie2.FinX W.S.Y
def columnOfCoordinates (u : D.what₂.Word) (x : Fin (W.P.Dc.a (W.P.I.wU u)) → ℂ) : D.what₂.Mu u :=
  ∑ i, x i • D.jN u (W.P.I.eNu u (Pi.single i 1))
def ColumnCoordinateCondition : Prop :=
  ∀ u, Function.Bijective (_root_.GlobalTheory.MiTop.columnOfCoordinates W u) ∧ (∀ x, _root_.GlobalTheory.MiTop.columnOfCoordinates W u (cpt D.what₂.embLL x) = D.jN u (W.P.I.eNu u x)) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ x, fnorm (W.P.Dc.Xc (W.P.I.wU u) W.P.A3.fam3.base3.v0)
      (Formalism.L2.SG.JoinSI.cjv (Formalism.L2.SG.JoinSI.twQ W.P) x) = r * ‖_root_.GlobalTheory.MiTop.columnOfCoordinates W u x‖
def IsColumnForm (u : D.what₂.Word) (T : Cu W.S.X u W.S.Y.hK) (φ : D.what₂.Mu u) : Prop :=
  Formalism.L2.SG.ColDict.colDictL W.S.X (W.S.tr u) W.S.Y.hK T = (D.eMu u φ).1
def PairingFormCondition (v : (W.Q.Rl.MY 0).Vec) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ e ∈ (_root_.GlobalTheory.MiS.packageCoefficientSpace W).EEl true, ∀ (u : D.what₂.Word) (m : (W.Q.F.fc (_root_.GlobalTheory.MiS.packageCoefficientSpace W).zs).Dc.Mem), HEq m (W.P.I.wU u) →
    ∀ (x : Fin (W.P.Dc.a (W.P.I.wU u)) → ℂ) (x' : Fin ((W.Q.F.fc (_root_.GlobalTheory.MiS.packageCoefficientSpace W).zs).Dc.a m) → ℂ), HEq x x' →
    ∀ T b, _root_.GlobalTheory.MiTop.IsColumnForm W u T (_root_.GlobalTheory.MiTop.columnOfCoordinates W u x) →
      _root_.GlobalTheory.MiTop.IsPairing' W u (show GA D (D.sp.Y 0) from W.Q.tS) (_root_.GlobalTheory.MiTop.rowFormOfVector W (Tw.out (s := Formalism.L2.SG.JoinSI.twQ W.P) (E := W.Q.Rl.HE.H) e) (PiTensorProduct.tprod ℂ v)) T b →
      ⟪W.Q.sEE e, (W.Q.F.fc (_root_.GlobalTheory.MiS.packageCoefficientSpace W).zs).Sp.Pu m (Formalism.L2.SG.JoinSI.cjv (Formalism.L2.SG.JoinSI.twQ W.P) x')⟫_ℂ =
        cj (Formalism.L2.SG.JoinSI.twQ W.P) (κ * b)
def IsShiftOperator (z : GA D (D.sp.Y 0)) (V : W.Q.Rl.HE.H →ₗ[ℂ] W.Q.Rl.HE.H) : Prop :=
  (∀ e v, _root_.GlobalTheory.MiTop.rowFormOfVector W (V e) v = rTrans (show GA D (Yc D 0) from z) (_root_.GlobalTheory.MiTop.rowFormOfVector W e v)) ∧ (∀ e, ‖V e‖ = ‖e‖) ∧
    ∀ e, W.Q.Rl.HE.e e ∈ W.Q.Rl.toRealDat.EEat (W.Q.Rl.toRealDat.levR W.Q.F.lv2 true) →
      W.Q.Rl.HE.e (V e) ∈ W.Q.Rl.toRealDat.EEat (W.Q.Rl.toRealDat.levR W.Q.F.lv2 true)
def BottomRelation (z : GA D (D.sp.Y 0)) {u : D.what₂.Word} (d : _root_.GlobalTheory.MiTop.BottomData W u) : Prop :=
  ∃ R : D.what₂.Mu u ≃ₗᵢ[ℂ] D.what₂.Mu u, ∀ (φ φ' : D.what₂.Mu u), ∀ T ∈ _root_.GlobalTheory.MiTop.BaseRowSpace W, ∀ T' ∈ _root_.GlobalTheory.MiTop.BaseRowSpace W, ∀ α α' : ℂ,
    (∀ y v, α * d.per φ T y v + α' * d.per φ' T' y v = 0) →
    ∀ (v : SmT (W.Q.Rl.MY 0)) C C' b b', _root_.GlobalTheory.MiTop.IsColumnForm W u C (R φ) → _root_.GlobalTheory.MiTop.IsColumnForm W u C' (R φ') →
      _root_.GlobalTheory.MiTop.IsPairing' W u (z * (show GA D (D.sp.Y 0) from W.Q.tS)) (T v) C b →
      _root_.GlobalTheory.MiTop.IsPairing' W u (z * (show GA D (D.sp.Y 0) from W.Q.tS)) (T' v) C' b' → α * b + α' * b' = 0
end GlobalTheory.MiTop
namespace GlobalTheory.MiTop
end GlobalTheory.MiTop
end
end


