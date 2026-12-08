-- Prove2me | solution 1 for GlobalTheory.SeeSaw.LocPlInhab.exists_locPl_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:08:32.9176+00:00
-- url     : https://prove2.me/submissions/96501c32-4ba4-48c2-a7d4-5415773ff46a

import Mathlib
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_77.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDblClosed
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHeisenbergCombinationSplitPlaceDatum
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSBExtFunEqHalfInd
import Definitions.hex_0d.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteOfPlaces
import Definitions.hex_58.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLocPlOff
import Theorems.hex_40.hex_27.Thm_GlobalTheory_SeeSaw_LocPlInhab_exists_locPl
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_62.Thm_GlobalTheory_FinPl_PlacesTest_exists_one_place
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_55.hex_58.Thm_GlobalTheory_LocMod_PinModel_exists_isOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil GlobalTheory.LocMod ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LocPlInhab
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {S T : HSp D}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.SeeSaw.LocPlInhab
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    {M : GlobalTheory.FinPl.Lat S} {M' : GlobalTheory.FinPl.Lat T} (hS : IsSelfDualC S M) (hT : IsSelfDualC T M') (Z : Finset (GlobalTheory.FinPl.Pl D)) :
    ∃ L : LocPl ψ S T M M', L.q.v ∉ Z ∧ ∃ x, prodDat (fun _ : Fin 1 => L) x = 1 := by
  obtain ⟨v, p, hv, hP⟩ := GlobalTheory.FinPl.PlacesTest.exists_one_place D Z
  obtain ⟨O, -, h0⟩ := GlobalTheory.LocMod.PinModel.exists_isOne (k := Fv D.host.F v) (Y := Fin T.rank) (Y' := Fin S.rank)
  obtain ⟨L, h1, -, h2⟩ := exists_locPl hψ p (hP.unit ()) (Frame.ofGL 1) (Frame.ofGL 1) O hS hT
  have hpv : v = p.v := by obtain ⟨_, h⟩ := (hP.mem v).1 rfl; first | exact h | exact h.symm
  exact ⟨L, by rw [h1, ← hpv]; exact hv, _, (h2 0).trans h0⟩
end GlobalTheory.SeeSaw.LocPlInhab
