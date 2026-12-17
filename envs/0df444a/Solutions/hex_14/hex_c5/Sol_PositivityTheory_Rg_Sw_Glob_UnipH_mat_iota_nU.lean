-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.UnipH.mat_iota_nU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:58:50.44353+00:00
-- url     : https://prove2.me/submissions/947d2547-304c-4e9b-b63e-29f63fb3be98

import Definitions.hex_b4.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenC
import Definitions.hex_c1.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenA
import Definitions.hex_00.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelHeisenbergPhaseEqCexpRealPoints
import Definitions.hex_20.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMultiplierTemperate
import Definitions.hex_ff.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_UnipotentPartBlockMatrix
import Theorems.hex_b9.hex_10.Thm_PositivityTheory_Rg_Sw_Glob_UnipH_unipotent_part_block_matrix
import Theorems.hex_9f.hex_a4.Thm_PositivityTheory_Rg_Sw_Glob_UnipH_compAt_ur
import Theorems.hex_28.hex_f9.Thm_PositivityTheory_Rg_Sw_Glob_UnipH_fin_ur
import Theorems.hex_f0.hex_f3.Thm_PositivityTheory_Rg_Sw_Glob_UnipH_one_eq_block_matrix
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_bb.hex_6a.Thm_GlobalTheory_StabAtPlace_mx_ext
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f
import Theorems.hex_d2.hex_e5.Thm_P2M_PositivityTheory_Rg_Sw_Glob_OG_compAt_one__60fbd97c225f
import Theorems.hex_e3.hex_63.Thm_P2M_PositivityTheory_Rg_Sw_Glob_OG_compAt_zero__d1261ed8a2b3
import Theorems.hex_4b.hex_b5.Thm_PositivityTheory_Rg_Sw_Glob_OG_component_block_matrix
import Theorems.hex_5f.hex_0c.Thm_PositivityTheory_Rg_Sw_Glob_OG_finite_part_block_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.UnipH
variable {D : D7}
namespace PositivityTheory.Rg.Sw.Glob.UnipH
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) {τ : D.what₂.Tau} {n : ℕ} {ι : GR n →* G D n}
    (hι : IsPlaceEmb θ τ ι) (y : GR n) (b : Matrix (Fin n) (Fin n) ℂ) (hyb : mR y = nU b) :
    mat (ι y) = blk4 1 (ur (mat (ι y))) 0 1 ∧ compAt θ τ (ur (mat (ι y))) = b ∧
      (∀ τ', τ' ≠ τ → compAt θ τ' (ur (mat (ι y))) = 0) ∧ (ur (mat (ι y))).map (finPart D) = 0 := by
  obtain ⟨h1, h2, h3⟩ := hι.2 y
  have e1 : compAt θ τ (ur (mat (ι y))) = b := by
    rw [compAt_ur, h1, hyb]
    exact unipotent_part_block_matrix 1 b 0 1
  have e2 : ∀ τ', τ' ≠ τ → compAt θ τ' (ur (mat (ι y))) = 0 := by
    intro τ' h
    rw [compAt_ur, h2 τ' h, one_eq_block_matrix, unipotent_part_block_matrix]
  have e3 : (ur (mat (ι y))).map (finPart D) = 0 := by
    rw [fin_ur, h3, one_eq_block_matrix, unipotent_part_block_matrix]
  refine ⟨?_, e1, e2, e3⟩
  apply GlobalTheory.StabAtPlace.mx_ext hθ
  · rw [h3, OG.finite_part_block_matrix, e3, Matrix.map_zero _ (map_zero (finPart D)), Matrix.map_one _ (map_zero (finPart D)) (map_one (finPart D)),
      one_eq_block_matrix]
  · intro τ'
    rw [OG.component_block_matrix, OG.compAt_zero', OG.compAt_one']
    by_cases h : τ' = τ
    · subst h
      rw [h1, hyb, e1]
      rfl
    · rw [h2 τ' h, e2 τ' h, one_eq_block_matrix]
end PositivityTheory.Rg.Sw.Glob.UnipH
