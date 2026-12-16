-- Prove2me | Definitions.hex_2e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisionLocalDataPreservedDivisionLatticeChange
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisionLocalDataPreservedDivisionLatticeChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:18:04.371339+00:00
-- url     : https://prove2.me/theorems/2ee6cafc-09ea-5384-b7c9-8f7f0ab7b126
-- title:
--   Division Local Data Preserved Division Lattice Change
-- statement:
--   Definitions and structural lemmas for Division Local Data Preserved Division Lattice Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisionLocalDataPreservedDivisionLatticeChange.lean

import Definitions.hex_a8.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLocalDataTransportDivision
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6f.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_pad
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_84.hex_af.Thm_Formalism_L2_PjFree_supN_nonneg
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c1.hex_ef.Thm_Formalism_L2_Pj_l2Norm_nonneg_bis
import Theorems.hex_3b.hex_77.Thm_Formalism_L2_Pj_l2Norm_smul_alt
import Theorems.hex_fa.hex_cd.Thm_Formalism_L2_Pj_supN_nonneg
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_1f.hex_8d.Thm_GlobalTheory_GalTheta_IsTr_pad
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_Toroidal_IsToricChart_forms
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Db GlobalTheory.Mem.Top.Bl.WitTr NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Top.Bl.WitTr
open Formalism.L2.Geo
open Formalism.L2.Geo.PadPkg renaming md → padMd
open Formalism.L2.Geo.CompatiblePlaces' renaming md → tiedMd
namespace GeoDivTr
section Gen
variable {D : D7} (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ)
set_option maxHeartbeats 4000000 in

@[reducible] def datBk {Lev : Type} (w : Dat (setDiv D N h) Lev) : Dat D Lev := { w with }
set_option maxHeartbeats 4000000 in

@[reducible] def mdlT {p : ℕ} [Fact p.Prime] {M : ℕ} {rk : DV.Emb D p → ℕ} (m : DV.Mdl D p M rk) : DV.Mdl (setDiv D N h) p M rk := { m with }
set_option maxHeartbeats 4000000 in

@[reducible] def locT {M j p : ℕ} (l : ModuliIntegralCharts.Loc D M j p) : ModuliIntegralCharts.Loc (setDiv D N h) M j p := { l with }
set_option maxHeartbeats 4000000 in

@[reducible] def padT {M j : ℕ} {Comp : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
    (P : PadPkg D M j Comp jC ng) : PadPkg (setDiv D N h) M j Comp jC ng :=
  { P with
    loc := fun p => locT N h (P.loc p)
    ex := fun p => { P.ex p with }
    locB := fun p hp => { P.locB p hp with }
    pbKF := fun p _ k => P.pbKF p k
    bc := fun p z => P.bc p z
    md := fun p _ la z => mdlT N h (padMd P p la z) }
set_option maxHeartbeats 4000000 in

@[reducible] def shimUT {G : DV.Geo D.what₂.LL} {Lev : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
    {w : Dat (setDiv D N h) Lev} (U : ShimU D G jC ng (datBk N h w)) : ShimU (setDiv D N h) G jC ng w :=
  { U with alg := { U.alg with }, pad := padT N h U.pad }
@[reducible] def wtB {j : ℕ} (w : WeightFamilies.Wt (setDiv D N h) j) : WeightFamilies.Wt D j := { w with }
set_option maxHeartbeats 8000000 in

@[reducible] def formsT {G : DV.Geo D.what₂.LL} {NW : ℕ → ℕ} {CompW : ℕ → Type} [∀ j, Fintype (CompW j)]
    {algW : ∀ j, AlgPkg G D.what₂.Tau (NW j) (CompW j)} {PtY : ℕ → ℕ → Type}
    (P : FormsPkg D G NW CompW algW PtY) :
    FormsPkg (setDiv D N h) G NW CompW (fun j => { algW j with }) PtY where
  KO := P.KO
  fKO := P.fKO
  nfKO := P.nfKO
  eO := P.eO
  kL := P.kL
  kL_eO := P.kL_eO
  Cusp := fun j w => P.Cusp j (wtB N h w)
  acgC := fun j w => P.acgC j (wtB N h w)
  modC := fun j w => P.modC j (wtB N h w)
  fdC := fun j w => P.fdC j (wtB N h w)
  modOC := fun j w => P.modOC j (wtB N h w)
  towC := fun j w => P.towC j (wtB N h w)
  cmp := fun j w c => P.cmp j (wtB N h w) c
  cmp_mem := fun j w c F => P.cmp_mem j (wtB N h w) c F
  cmp_cusp := fun j w c F => P.cmp_cusp j (wtB N h w) c F
  cmp_span := fun j h1 h2 w s hs => P.cmp_span j h1 h2 (wtB N h w) s hs
  cmp_indep := fun j w _ v hv => P.cmp_indep j (wtB N h w) v hv
  mulC := fun j w w' F F' => P.mulC j (wtB N h w) (wtB N h w') F F'
  cmp_mul := fun j w w' c F F' => P.cmp_mul j (wtB N h w) (wtB N h w') c F F'
  supN := fun j w => P.supN j (wtB N h w)
  supN_nonneg := fun j w => P.supN_nonneg j (wtB N h w)
  supN_eq_zero := fun j w => P.supN_eq_zero j (wtB N h w)
  supN_smul := fun j w => P.supN_smul j (wtB N h w)
  supN_add := fun j w => P.supN_add j (wtB N h w)
  l2NormAlt := fun j w => P.l2NormAlt j (wtB N h w)
  l2Norm_nonneg_bis := fun j w => P.l2Norm_nonneg_bis j (wtB N h w)
  l2Norm_eq_zero_iff := fun j w => P.l2Norm_eq_zero_iff j (wtB N h w)
  l2Norm_smul_alt := fun j w => P.l2Norm_smul_alt j (wtB N h w)
  l2Norm_add_le' := fun j w => P.l2Norm_add_le' j (wtB N h w)
  l2Norm_le_supNorm_alt := fun j w => P.l2Norm_le_supNorm_alt j (wtB N h w)
  Cu := P.Cu
  Xc := P.Xc
  Xc_lat := P.Xc_lat
  FJt := fun j c χ w => P.FJt j c χ (wtB N h w)
  acgF := fun j c χ w => P.acgF j c χ (wtB N h w)
  modF := fun j c χ w => P.modF j c χ (wtB N h w)
  sg := fun j c χ w => P.sg j c χ (wtB N h w)
  Pt := P.Pt
  pt66 := P.pt66
  vAtC := fun j la y w => P.vAtC j la y (wtB N h w)
  vAtC_zero := fun j la y w => P.vAtC_zero j la y (wtB N h w)
  vAtC_ne_bot := fun j la y w => P.vAtC_ne_bot j la y (wtB N h w)
  vAtC_add := fun j la y w => P.vAtC_add j la y (wtB N h w)
  vAtC_smul := fun j la y w => P.vAtC_smul j la y (wtB N h w)
  vAtC_mul := fun j la y w w' => P.vAtC_mul j la y (wtB N h w) (wtB N h w')
  thAll := fun j w => P.thAll j (wtB N h w)
  shortTh := fun j w => P.shortTh j (wtB N h w)
set_option maxHeartbeats 8000000 in

def famT {G : DV.Geo D.what₂.LL} {Lev : Type} (F : ShimFam D G Lev) : ShimFam (setDiv D N h) G Lev :=
  { F with
    U := fun w => shimUT N h (F.U (datBk N h w))
    forms := formsT N h F.forms }
end Gen
end GeoDivTr
open GeoDivTr
end GlobalTheory.Mem.Top.Bl.WitTr
end


