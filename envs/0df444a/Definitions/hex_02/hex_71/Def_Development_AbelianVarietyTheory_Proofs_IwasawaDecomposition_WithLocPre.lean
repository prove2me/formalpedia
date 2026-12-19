-- Prove2me | Definitions.hex_02.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WithLocPre
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WithLocPre
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:38:27.060053+00:00
-- url     : https://prove2.me/theorems/0271c4a7-c7fd-5f0c-b4bc-883e2e547c5d
-- title:
--   With Loc Pre
-- statement:
--   Definitions and structural lemmas for With Loc Pre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WithLocPre.lean

import Mathlib
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_8c.hex_07.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotGeoClFalse
import Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_c9.hex_d0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_split
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_f9.hex_cc.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_xi_inj
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_f2.hex_e6.Thm_P2M_Formalism_MainNotions_GL3Columns_aux__atP_557297a2f0b5
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.Up GlobalTheory.Mem.SRe GlobalTheory.Mem.R3.Rw
open GlobalTheory.HeightCounting GlobalTheory.Mem.R3.Tr
noncomputable section
namespace GlobalTheory.LayerMove
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure Mv (D : D7) : Type 1 where
  N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V
  h : D.what₂.Word → ℝ
  dsig : D.what₂.Tau → ℝ
  dsig_pos : ∀ ρ, 0 < dsig ρ
  s : Formalism.MainNotions.S.Draft.SData D.R (↥D.host.F) D.host.E D.conjF D.what₂.Word D.what₂.Tau D.hcW
  s_split : ∀ p : HeightOneSpectrum (𝓞 ↥D.host.F),
    (s.atP p).split.isSome = true ↔ Formalism.MainNotions.S.Loc.resChar p ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ)
  s_HH : Module.finrank ℂ s.HH = D.what₂.Dall
  s_Cu : (u : D.what₂.Word) → s.Cu u ≃ₗ[ℂ] ↥(D.mem u).A.Mu0
  s_PlF : s.PlF ≃ HeightOneSpectrum (𝓞 ↥D.host.F)
  s_Cu_isom : ∀ (u : D.what₂.Word) (x y : s.Cu u), inner ℂ x y = (D.fm u).ipC 0 ↑((s_Cu u) x) ↑((s_Cu u) y)
  sEE : D.what₂.EE →ₗᵢ⋆[ℂ] s.HH
abbrev Mv.D {D : D7} (m : Mv D) : D7 :=
  { (setDiv D m.N m.h) with
    dsig := m.dsig
    dsig_pos := m.dsig_pos
    s := m.s
    s_split := m.s_split
    s_HH := m.s_HH
    s_Cu := m.s_Cu
    s_PlF := m.s_PlF
    s_Cu_isom := m.s_Cu_isom
    sEE := m.sEE }
section
variable {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T) (Z : w.Lt) (S' : SStage B w.C Z.W)
  (N : ∀ u, Submodule (𝓞 B.LL) (Z.V.div.Nu u).V) (h : B.Word → ℝ)
def mvOf : Mv (w.D Z) :=
  ⟨N, h, (w.D (upL Z S' N h)).dsig, (w.D (upL Z S' N h)).dsig_pos, (w.D (upL Z S' N h)).s, (w.D (upL Z S' N h)).s_split,
    (w.D (upL Z S' N h)).s_HH, (w.D (upL Z S' N h)).s_Cu, (w.D (upL Z S' N h)).s_PlF, (w.D (upL Z S' N h)).s_Cu_isom,
    (w.D (upL Z S' N h)).sEE⟩
end
variable {D : D7} (m : Mv D)
def Mv.pre {D₀ : D7} {L : LocAll (lay0 D₀)} (m : Mv (withLoc L)) : Mv D₀ :=
  { N := (by with_unfolding_all exact (m.N :))
    h := (by with_unfolding_all exact (m.h :))
    dsig := (by with_unfolding_all exact (m.dsig :))
    dsig_pos := (by with_unfolding_all exact (m.dsig_pos :))
    s := (by with_unfolding_all exact (m.s :))
    s_split := (by with_unfolding_all exact (m.s_split :))
    s_HH := (by with_unfolding_all exact (m.s_HH :))
    s_Cu := (by with_unfolding_all exact (m.s_Cu :))
    s_PlF := (by with_unfolding_all exact (m.s_PlF :))
    s_Cu_isom := (by with_unfolding_all exact (m.s_Cu_isom :))
    sEE := (by with_unfolding_all exact (m.sEE :)) }
def Mv.loc (L : LocAll (lay0 D)) : LocAll (lay0 m.D) := (by with_unfolding_all exact (L :))
def Mv.cf (cf : CharFrame D) : CharFrame m.D :=
  { P := (by with_unfolding_all exact (cf.P :))
    W := (by with_unfolding_all exact (cf.W :))
    mu0 := (by with_unfolding_all exact (cf.mu0 :))
    eta := (by with_unfolding_all exact (cf.eta :))
    chiPsi := (by with_unfolding_all exact (cf.chiPsi :))
    del := (by with_unfolding_all exact (cf.del :))
    del' := (by with_unfolding_all exact (cf.del' :))
    isMu0 := (by with_unfolding_all exact (cf.isMu0 :))
    isEta := (by with_unfolding_all exact (cf.isEta :))
    isChi := (by with_unfolding_all exact (cf.isChi :))
    isDel := (by with_unfolding_all exact (cf.isDel :))
    isDel' := (by with_unfolding_all exact (cf.isDel' :)) }
def Mv.ch (C : NChoice D) : NChoice m.D := { C with }
def Mv.xd (x : ThData D) : ThData m.D := { x with }
def Mv.tp {cf : CharFrame D} {C : NChoice D} (tp : TupTied D cf C) : TupTied m.D (m.cf cf) (m.ch C) :=
  { xi := (by with_unfolding_all exact (tp.xi :))
    xi_inj := (by with_unfolding_all exact (tp.xi_inj :))
    xi_fin := (by with_unfolding_all exact (tp.xi_fin :))
    xi_triv := (by with_unfolding_all exact (tp.xi_triv :))
    xi_tame := (by with_unfolding_all exact (tp.xi_tame :))
    psi := (by with_unfolding_all exact (tp.psi :))
    trueColumnChoices_heckeChar_reference_eq_one := (by with_unfolding_all exact (tp.trueColumnChoices_heckeChar_reference_eq_one :))
    xi_star := (by with_unfolding_all exact (tp.xi_star :))
    xi_star' := (by with_unfolding_all exact (tp.xi_star' :))
    xi_tw := (by with_unfolding_all exact (tp.xi_tw :))
    psi_is := (by with_unfolding_all exact (tp.psi_is :))
    psi_un := (by with_unfolding_all exact (tp.psi_un :)) }
def Mv.mt (M : Formalism.L2.MtFam D) : Formalism.L2.MtFam m.D := @fun x1 => @fun x2 => @fun x3 => @fun x4 =>
  { wt := (by with_unfolding_all exact ((@M ((x1)) ((x2)) ((x3)) ((x4))).wt : _))
    J := (by with_unfolding_all exact ((@M ((x1)) ((x2)) ((x3)) ((x4))).J : _))
    χ := (by with_unfolding_all exact ((@M ((x1)) ((x2)) ((x3)) ((x4))).χ : _))
    J_open := (by with_unfolding_all exact ((@M ((x1)) ((x2)) ((x3)) ((x4))).J_open : _))
    real := (by with_unfolding_all exact ((@M ((x1)) ((x2)) ((x3)) ((x4))).real : _))
    real_inj := (by with_unfolding_all exact ((@M ((x1)) ((x2)) ((x3)) ((x4))).real_inj : _))
    real_range := (by with_unfolding_all exact ((@M ((x1)) ((x2)) ((x3)) ((x4))).real_range : _)) }
end GlobalTheory.LayerMove
end


