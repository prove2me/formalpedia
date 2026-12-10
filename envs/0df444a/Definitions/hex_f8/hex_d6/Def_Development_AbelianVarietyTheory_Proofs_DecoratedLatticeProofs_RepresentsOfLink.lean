-- Prove2me | Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RepresentsOfLink
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RepresentsOfLink
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T15:57:59.11033+00:00
-- url     : https://prove2.me/theorems/f8d65b67-4b0b-55fa-8e71-4a95f524cae9
-- title:
--   Represents Of Link
-- statement:
--   Definitions and structural lemmas for Represents Of Link, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RepresentsOfLink.lean

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsFinCombSingleZero
import Definitions.hex_6e.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_UnimodularTower
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CentralEigenRealDatumFiniteSumFockProductsStatement
import Definitions.hex_14.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BilinearVacuumNonzeroCuspForm
import Definitions.hex_85.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealCentreActsByCharacterOnIsotypicSlicesStatement
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BilinearVacuumCentralCharacter
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftFockSumEqSumIteratedLiftsStatement
import Definitions.hex_bc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftFockSumEqSumIteratedLifts
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CentralEigenThetaIsFockVectorBoundedDegree
import Definitions.hex_dc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmZeroRat
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftPeriodRankZeroFubiniCompactQuotient
import Definitions.hex_5f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealTranslationCuspFormMapsEqSmoothLinearMap
import Definitions.hex_39.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealComponentCentralDefiniteUnitaryEqUnitScalar
import Definitions.hex_e5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalDefiniteSpaceH
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaUnfoldingEquivariantUnitaryGroups
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsPreserveThetaFunctions
import Definitions.hex_28.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctions
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_37.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RapidValOfCuspRapidDecay
import Definitions.hex_12.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepWeilDatumNonzeroFockVacuum
import Definitions.hex_76.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KFiniteSpanLeSpanRealIntertwinerValues
import Definitions.hex_50.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsContAutRTrans
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_c7.hex_3b.Thm_GlobalTheory_Chain_IoLift_FockOrbit_CoefCont_sum
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_17.hex_5b.Thm_GlobalTheory_Dec_PsiEig_LocAn_sum
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_33.hex_86.Thm_GlobalTheory_FockAlg_HarmStable_DegZero_comm
import Theorems.hex_97.hex_0b.Thm_GlobalTheory_GalTheta_Period_period
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_f5.hex_b7.Thm_GlobalTheory_SeeSawComm_comm
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_0a.hex_f5.Thm_PI_TermsAtPtFiniteW_IntE_sum
import Theorems.hex_7c.hex_d3.Thm_PI_UnitaryGroupMassFormula_LCG_DIdx_step
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
import Theorems.hex_f5.hex_c9.Thm_PI_UnitaryGroupMassFormula_QmMove_step
import Theorems.hex_18.hex_4d.Thm_PI_VolSemiDirect_W_Cj_step
import Theorems.hex_ef.hex_b3.Thm_PI_WAU_B_step
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower
open GlobalTheory.ChainOnto (Com PiLocalization₂)
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SeeSawCompare
variable {D : D7} {u : D.what₂.Word}
abbrev Live (D : D7) (u : D.what₂.Word) : Type := ∀ j, Submodule ℂ (Fn D u j)
variable (W : Live D u) {c : Com D}
structure PassageOn : Prop where
  ff_ram : ∀ i, i + 2 ≤ D.R.m → ∀ ε, ∀ φ ∈ Ram D u i ⊓ W i, ffStar D u i ε φ ∈ Ram D u i ⊓ W i
  ker_ram : ∀ i, i + 3 ≤ D.R.m → ∀ φ ∈ Ram D u i ⊓ W i, Formalism.MainNotions.product_first_zeroth_parts.KT D u i φ ∈ Ram D u (i + 1) ⊓ W (i + 1)
  comm : ∀ i, i + 3 ≤ D.R.m → ∃ a : ℂ, a ≠ 0 ∧ ∀ ε, ∀ φ ∈ Ram D u i ⊓ W i,
    ffStar D u (i + 1) ε (Formalism.MainNotions.product_first_zeroth_parts.KT D u i φ) = a • Formalism.MainNotions.product_first_zeroth_parts.KT D u i (ffStar D u i ε φ)
  bij : ∀ ε, Set.BijOn (ffStar D u 0 ε) (Ram D u 0) (Ram D u 0)
structure ColIsOn {X : HSp D} {j : ℕ} (A : ColOn c u X j) : Prop where
  rank : X.rank = D.R.N j
  sig : ∀ τ : D.host.E →+* ℂ, X.sig τ = (D.R.N j, 0)
  fin : A.K ≤ GfC X
  opn : ∃ U : Subgroup (GA D X), IsOpen (U : Set (GA D X)) ∧ U ⊓ GfC X ≤ A.K
  inj : ∀ φ : Fm D u j, (φ : Fn D u j) ∈ W j → A.a φ = 0 → φ = 0
  cont : ∀ φ v, IsContAut X (A.sc φ v)
structure StepIsOn {X X' : HSp D} {j : ℕ} {A : ColOn c u X j} {A' : ColOn c u X' (j + 1)} (k : ColStep A A') (vol : Vol X) :
    Prop where
  weil : IsWeilDatumO c.ψ X X' (c.μ (j + 1)) (c.μ (j + 1)) k.om
  theta : ∀ P, IsThetaFunO c.ψ X X' (k.pt P)
  maps : ∀ φ ∈ Fm D u j ⊓ W j, Formalism.MainNotions.product_first_zeroth_parts.KT D u j φ ∈ Fm D u (j + 1) ⊓ W (j + 1)
  it_ne : k.it ≠ 0
  sum : ∀ (φ : Fm D u j) (φ' : Fm D u (j + 1)), (φ : Fn D u j) ∈ W j → (φ' : Fn D u (j + 1)) = Formalism.MainNotions.product_first_zeroth_parts.KT D u j φ →
    ∀ P v, k.lift vol (A.sc φ v) P = A'.sc φ' (k.it P v)
structure NodeIsOn {ρ j : ℕ} (N : Node c u ρ j) : Prop where
  row : N.row.Is c j
  col : ColIsOn W N.col
  line : Represents N.B.L (-((D.mem u).A.T : D.host.E))
  base : N.b ∈ GfC N.B.V
  unimod : Unimod (besGrp N.B.d N.B.o) N.B.μR
section Dbl
variable {σ j : ℕ} {N : Node c u (σ + 1) j} {N' : Node c u σ (j + 1 + 1)} (d : Dbl N N')
def SuppA (x : GA D N.B.V) : Prop :=
  ∀ P₁ P₂ (φ : Fm D u j), (φ : Fn D u j) ∈ Ram D u j ⊓ W j → ∀ v,
    ∀ h₁ ∉ dcos (jacGrp d.J.d) d.b d.row.lev, ∀ h₂, d.hand P₁ P₂ (N.col.sc φ v) (x * N.b) h₁ h₂ = 0
def SuppB (x : GA D N.B.V) : Prop :=
  ∀ P₁ P₂ (φ : Fm D u j), (φ : Fn D u j) ∈ Ram D u j ⊓ W j → ∀ v, ∀ x₁ ∈ GinfC d.J.W,
    ∀ h₂ ∉ dcos (besGrp N'.B.d N'.B.o) N'.b N'.row.lev, d.hand P₁ P₂ (N.col.sc φ v) (x * N.b) (x₁ * d.b) h₂ = 0
def ValAt (x : GA D N.B.V) : Prop :=
  ∀ P₁ P₂, ∀ x₁ ∈ GinfC d.J.W, ∀ x₂ ∈ GinfC N'.B.V,
    ∃ (n : ℕ) (Q₁ : Fin n → PolF D d.J.W₀.rank N.B.A.rank) (Q₂ : Fin n → PolF D N'.B.A.rank d.J.W₀.rank),
      ∀ φ φ' : Fm D u j, (φ : Fn D u j) ∈ Ram D u j ⊓ W j → (φ' : Fn D u j) = ffStar D u j d.ε φ → ∀ v,
        d.hand P₁ P₂ (N.col.sc φ v) (x * N.b) (x₁ * d.b) (x₂ * N'.b) =
          ∑ i, d.k₂.lift d.J.v0 (d.k₁.lift N.B.vA (N.col.sc φ' v) (Q₁ i)) (Q₂ i)
structure DblIsOn : Prop where
  row : d.row.Is c (j + 1)
  col : ColIsOn W d.col
  base : d.b ∈ GfC d.J.W
  unimod : Unimod (jacGrp d.J.d) d.J.μR
  step₁ : RowStep (j + 1) d.p₁ d.s₁
  step₂ : RowStep (j + 1 + 1) d.p₂ d.s₂
  ker₁ : StepIsOn W d.k₁ N.B.vA
  ker₂ : StepIsOn W d.k₂ d.J.v0
  supp₁ : ∀ x ∈ GinfC N.B.V, SuppA W d x
  supp₂ : ∀ x ∈ GinfC N.B.V, SuppB W d x
  val : ∀ x ∈ GinfC N.B.V, ValAt W d x
end Dbl
section Fin2
variable {j : ℕ} {N : Node c u 0 j} {T : HSp D} {top : RowOn T} (e : Fin2 N top)
def ValTop : Prop :=
  ∀ P₁ P₂, ∀ x ∈ GinfC N.B.V,
    ∃ (n : ℕ) (Q₁ : Fin n → PolF D e.t.J.W.rank N.B.A.rank) (Q₂ : Fin n → PolF D e.X.rank e.t.J.W.rank),
      ∀ φ φ' : Fm D u j, (φ : Fn D u j) ∈ Ram D u j ⊓ W j → (φ' : Fn D u j) = ffStar D u j e.ε φ → ∀ v h',
        e.inner P₁ P₂ (N.col.sc φ v) (x * N.b) h' =
          ∑ i, e.k₂.lift e.t.s.vW (e.k₁.lift N.B.vA (N.col.sc φ' v) (Q₁ i)) (Q₂ i) (e.o.emb (h', 1))
def PeriodTop : Prop :=
  ∀ (φ : Fm D u (j + 1 + 1)) (φ' : Fn D u D.R.m), (φ : Fn D u (j + 1 + 1)) ∈ W (j + 1 + 1) → HEq φ' (φ : Fn D u (j + 1 + 1)) →
    ∀ (F : (D.mem u).P.Mt) v w,
      ∫ h' in top.fd, PiLocalization₂.val (e.ι F) w h' * e.col₂.sc φ v (e.o.emb (h', 1)) ∂top.ν = e.br v w * (D.mem u).P.Ptil φ' F
structure FinIsOn : Prop where
  idx : j + 1 + 1 = D.R.m
  row : e.row.Is c (j + 1)
  top_is : top.st.Is c (j + 1 + 1)
  top_cont : ∀ (y : top.st.CC c) w, IsContAut T (PiLocalization₂.val y w)
  col₁ : ColIsOn W e.col₁
  col₂ : ColIsOn W e.col₂
  line : e.L.rank = 1 ∧ Represents e.L ((D.mem u).A.T : D.host.E)
  step₁ : RowStep (j + 1) e.p₁ e.t.s
  is₂ : e.p₂.Is (j + 1 + 1)
  onto₂ : e.row.st.KF ≤ Submodule.span ℂ {x | ∃ P, ∃ w ∈ top.st.KF, x = e.p₂.It P w}
  χS : e.t.χS = c.chS (j + 1 + 1)
  χT : e.t.χT = c.chT (j + 1 + 1)
  om : e.t.om = e.p₂.ω
  μ : e.t.vT.μ = top.ν
  fd : e.t.vT.𝓕 = top.fd
  ker₁ : StepIsOn W e.k₁ N.B.vA
  ker₂ : StepIsOn W e.k₂ e.t.s.vW
  val : ValTop W e
  br_ne : e.br ≠ 0
  period : PeriodTop W e
end Fin2
noncomputable def TowerIsOn {T : HSp D} {top : RowOn T} : {ρ j : ℕ} → {N : Node c u ρ j} → Tower c u top ρ j N → Prop
  | _, _, N, .last e => NodeIsOn W N ∧ FinIsOn W e
  | _, _, N, .step _ d t => NodeIsOn W N ∧ DblIsOn W d ∧ TowerIsOn t
def LawsOn : Prop :=
  PassageOn W ∧ ∃ c : Com D, c.Is ∧ IsSharp c ∧ ∃ (T : HSp D) (top : RowOn T) (N : Node c u D.R.rS 0)
    (t : Tower c u top D.R.rS 0 N), TowerIsOn W t ∧ LinkP N
structure Kept : Prop where
  ker : ∀ j, j < D.R.m → ∀ φ ∈ Fm D u j ⊓ W j, Formalism.MainNotions.product_first_zeroth_parts.KT D u j φ ∈ W (j + 1)
  ff : ∀ j, j + 2 ≤ D.R.m → ∀ ε, ∀ φ ∈ Ram D u j ⊓ W j, ffStar D u j ε φ ∈ W j
variable {W}
section Step
variable {X X' : HSp D} {j : ℕ} {A : ColOn c u X j} {A' : ColOn c u X' (j + 1)} {k : ColStep A A'} {vol : Vol X}
end Step
end GlobalTheory.SeeSawCompare
end


