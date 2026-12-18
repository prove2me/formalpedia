-- Prove2me | Definitions.hex_96.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_RFChoiceP
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_RFChoiceP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:38:33.784333+00:00
-- url     : https://prove2.me/theorems/965274ba-25ac-5596-abfb-b6691bb80888
-- title:
--   RFChoice P
-- statement:
--   Definitions and structural lemmas for RFChoice P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/GrowthWeightBounds/RFChoiceP.lean

import Definitions.hex_ad.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_GrowthPiAt
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_02.hex_7c.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_sep
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_b8.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_T_ne
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_c6.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_T_ne
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_89.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_sep
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a5.hex_b5.Thm_GlobalTheory_Dec_GelfSepProof_sep
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_45.hex_0c.Thm_GlobalTheory_IrredSB_sep
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_OneRep_Repr_sum
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_UnitLemma_Desc_FieldIdem_map
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_d0.hex_eb.Thm_PI_PolynomialProperness_TauN_T_ne
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.Bc.ArchbcB.B
open PositivityTheory.Rg.BcB.Desc PositivityTheory.AutomorphicGaloisHodgeTate.D
namespace PositivityTheory.Rg.BcB.F.FrE
attribute [local instance] borelG borelF borelA borelH GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def RF_same {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (d : LocData E n) : Prop :=
  d.S₀ = F₀.d₀.S₀ ∧ d.Bad = F₀.d₀.Bad ∧ d.μ = F₀.d₀.μ ∧ d.ϖ = F₀.d₀.ϖ ∧ d.K' = F₀.d₀.K' ∧ d.X = F₀.d₀.X ∧
  d.L = F₀.d₀.L ∧ d.fix = F₀.d₀.fix ∧ d.KB = F₀.d₀.KB
def RF_T_in {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (d : LocData E n) (Z : Finset (Pl E)) (βx : Pl E → Fin (n / 2) → ℂˣ) : Prop :=
  ∀ w ∈ d.T, w ∈ F₀.Sec ∧ ¬ IsSplitAt w ∧ w ∉ Z ∧ IsWitt n w (d.b w) ∧ IsExtOf2 π w (βx w)
def valU (d : LocData E n) (w : Pl E) (β : Fin (n / 2) → ℂˣ) : ℂ := (d.c w).sum fun x t => t * (dlt n w (lOf x) * pw β (lOf x))
def valG (d : LocData E n) (a : ℕ) (w : Pl E) (s : Finset (Fin (n / 2))) (h : LocData.admitted n a s) (ξa : Fin a → ℂˣ)
    (ξb : Fin (n - a) → ℂˣ) : ℂ :=
  (d.c w).sum fun x t => t * (-qh w) ^ (-vRes n a (lOf x) s) * ev2 w ξa ξb (restr x _ h.2.1) (restr x _ h.2.2)
def RF_choiceT {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (d : LocData E n) : Prop :=
  ∀ i s₁ s₂ Pa Pb D, F₀.Cand d i s₁ s₂ Pa Pb D → ∀ w ∈ d.T, ∀ s (h : LocData.admitted n (F₀.C.a i) s) ξa ξb,
  JEig Pa Pb w (F₀.d₀.ϖ w) ξa ξb → valG d _ w s h ξa ξb ≠ 0 → N3.Mono ξa ∧ N3.Mono ξb ∧ (CG.mk π).HasSat w
    ((Finset.univ.val.map ξa).map (· * (F₀.μ ^ (n - F₀.C.a i)).val w) + (Finset.univ.val.map ξb).map (· * (F₀.μ ^ F₀.C.a i).val w))
def RF_choiceM {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (d : LocData E n) (m : ℕ) : Prop :=
  ∀ i s₁ s₂ Pa Pb D, F₀.Cand d i s₁ s₂ Pa Pb D → ∀ w ∈ d.T, Module.finrank ℂ ↥(fixed (pairAt Pa Pb w) (I2 (F₀.C.a i) (n - F₀.C.a i) w)) ≤ m
def RF_choiceP {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (d : LocData E n) (m : ℕ) (βx : Pl E → Fin (n / 2) → ℂˣ) :
    Prop :=
  ∀ (Pa : Pre E (F₀.C.a F₀.i₀)) (Pb : Pre E (n - F₀.C.a F₀.i₀)), IsOne Pa F₀.π' → Pb.c = 0 → ∀ w ∈ d.T,
    Module.finrank ℂ ↥(fixed (pairAt Pa Pb w) (I2 _ _ w)) ≤ m ∧ ∀ s (h : LocData.admitted n (F₀.C.a F₀.i₀) s) ξb, ∃ ξ,
      N3.Mono ξ ∧ (∀ x : Fin n → ℤ, pw ξ (restr x _ h.2.1) = pw (βx w) (lOf x)) ∧ JEig Pa Pb w (F₀.d₀.ϖ w) ξ ξb ∧
        valG d _ w s h ξ ξb = 1 ∧ ∀ ξ', JEig Pa Pb w (F₀.d₀.ϖ w) ξ' ξb → valG d _ w s h ξ' ξb ≠ 0 → ξ' = ξ
def RF_eP {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (d : LocData E n) : Prop :=
  ∀ w ∈ d.S₀, ∃ v₀ ∈ fixed (F₀.τ w).ρ (d.K' w), ∃ l : _ →ₗ[ℂ] ℂ, l v₀ = 1 ∧ ∀ v ∈ fixed (F₀.τ w).ρ (d.K' w),
    hk (F₀.τ w).ρ (d.K' w) (d.e w) v = (((d.K' w).relIndex (GlobalTheory.LFun.KGL w n) : ℕ) : ℂ) • l v • v₀
def RF_choiceU {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (d : LocData E n) (m : ℕ) (βx : Pl E → Fin (n / 2) → ℂˣ) (fam : U.UFam F₀.Sec F₀.lam d.KU) : Prop :=
  ∀ j : fam.ι, (∀ w ∈ d.S₀, locOp (fam.σ j w) (d.KU w) (d.g₀ w) ≠ 0 → Comp (fam.π j) w (F₀.τ w)) ∧
    ∀ w ∈ d.T, Module.finrank ℂ ↥(fixed (fam.σ j w).ρ (d.KU w)) ≤ m ∧ ∀ β : Fin (n / 2) → ℂˣ,
      (∃ y ∈ fixed (fam.σ j w).ρ (iwU n w (d.b w)), y ≠ 0 ∧ ∀ l : Fin (n / 2) → ℤ, Cone l →
        levOp (fam.σ j w).ρ (KL n w) (iwU n w (d.b w)) (fU n w (d.b w) (d.ϖ w) l) LinearMap.id y =
          ((((iwU n w (d.b w)).relIndex (KL n w) : ℕ) : ℂ)⁻¹ * dlt n w l * pw β l) • y) → valU d w β ≠ 0 → β = βx w
def DOut {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (d : LocData E n) (D : Pre E n) : Prop :=
  (∀ v : InfinitePlace E, ∑ i, D.m i v.embedding = infOfWeight (F₀.lam v)) ∧
  (∀ τ m, π.HasInfChar τ m → ∑ i, D.m i τ = m) ∧ SplitLike D π ∧
  (∀ w ∈ d.T, ∀ B, (CG.mk π).HasSat w B → D.Sat w B) ∧ (∀ w, GlobalTheory.LGrp.IsSpherical (prodAt D w) (F₀.K w)) ∧
  ∀ i, HasKType (F₀.W (D.N i)) (D.V i)
def RF_sep {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (d : LocData E n) : Prop := ∀ D : Pre E n, DOut F₀ d D → IsOne D π
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure RunFrame {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π) (Z T₀ : Finset (Pl E)) : Type 1 where
  d : LocData E n
  same : RF_same F₀ d
  m : ℕ
  m_pos : 1 ≤ m
  ok : d.Ok
  mok : MLM.MOk d
  T_ne : d.T.Nonempty
  T_sup : T₀ ⊆ d.T
  βx : Pl E → Fin (n / 2) → ℂˣ
  T_in : RF_T_in F₀ d Z βx
  levOff : U.LevelOff F₀.Sec d.B d.KU
  fam : U.UFam F₀.Sec F₀.lam d.KU
  R : U.UMod fam d.B (d.gU m)
  choiceT : RF_choiceT F₀ d
  choiceM : RF_choiceM F₀ d m
  choiceP : RF_choiceP F₀ d m βx
  eP : RF_eP F₀ d
  choiceU : RF_choiceU F₀ d m βx fam
  sep : RF_sep F₀ d
end PositivityTheory.Rg.BcB.F.FrE
end


