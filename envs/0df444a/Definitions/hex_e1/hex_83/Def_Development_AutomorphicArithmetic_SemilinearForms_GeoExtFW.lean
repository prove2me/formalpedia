-- Prove2me | Definitions.hex_e1.hex_83.Def_Development_AutomorphicArithmetic_SemilinearForms_GeoExtFW
-- name    : Development_AutomorphicArithmetic_SemilinearForms_GeoExtFW
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T23:43:33.570689+00:00
-- url     : https://prove2.me/theorems/e183451b-7c62-53bf-9524-ca49e1e4e5b3
-- title:
--   Geo Ext FW
-- statement:
--   Definitions and structural lemmas for Geo Ext FW, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SemilinearForms/GeoExtFW.lean

import Mathlib
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftCharactersAgreeOverEnlargedBase
import Definitions.hex_ba.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsJEnl
import Definitions.hex_4a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChiROfEnlarged
import Definitions.hex_f9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoreBaseFramesEqModelFramesEnlargedCoefficientBa
import Definitions.hex_01.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseReadingZeroWithoutEvaluationProperty
import Definitions.hex_69.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KapMoved
import Definitions.hex_28.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KsFormBaseChangeCrd
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapEqOtoLLEOOfPin
import Definitions.hex_79.hex_b8.Def_Development_AutomorphicArithmetic_UnitTensorPairings_ExtVecPairingIndepOfBaseSamePre
import Definitions.hex_49.hex_a1.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspEvalPropertyIndepOfBaseSamePre
import Definitions.hex_d7.hex_3d.Def_Development_AutomorphicArithmetic_UnitTensorPairings_LocalCuspNormsIndepOfBaseSamePre
import Definitions.hex_01.hex_46.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspCoreDatumTransportOfSamePre
import Definitions.hex_dc.hex_73.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspFormCoordsIdentificationOfSamePre
import Definitions.hex_78.hex_ac.Def_Development_AutomorphicArithmetic_UnitTensorPairings_PointEquivFamilyTransportOfSamePre
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_2b.hex_41.Thm_GlobalTheory_FieldBCModel_alg_eq
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_MemLoc_FixR_alg_eq
import Theorems.hex_9f.hex_83.Thm_GlobalTheory_MemLoc_PhiFix_alg_eq
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Mult GlobalTheory.RealGeo
set_option maxHeartbeats 4000000
namespace UpperTheory.Mem.GeoExt
section Set
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m}
def setMu0 {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (m : ℕ → ((AE D)ˣ →* Circle)) :
    RealDat3 D A3 Ks :=
  { R with mu0 := m }
def fwBack {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] (R : RealDat3 D A3 T.Q.c.F) (m : ℕ → ((AE D)ˣ →* Circle))
    (h : ∀ i : Fin D.R.m, m ((i : ℕ) + 1) = R.mu0 ((i : ℕ) + 1)) {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
    {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec} (t : FWTie T (setMu0 R m).toRealDat κ v₀) :
    FWTie T R.toRealDat κ v₀ where
  alg_eq := t.alg_eq
  e := t.e
  ks := t.ks
  kap := t.kap
  pt := t.pt
  nrm_eq := t.nrm_eq
  laws := t.laws
  chiR := fun i σ hg => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := t.chiR i σ hg
    refine ⟨a1, a2, a3, fun x hx => ?_, fun hσ => (a5 hσ).trans (h i)⟩
    obtain ⟨y, hy1, hy2⟩ := a4 x hx
    exact ⟨y, by rw [← h i]; exact hy1, hy2⟩
  hv₀ := t.hv₀
  x0 := t.x0
  ev0 := t.ev0
  ev := t.ev
end Set
end UpperTheory.Mem.GeoExt
end


