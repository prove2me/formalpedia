-- Prove2me | solution 1 for GlobalTheory.FlatVecSum.datumFn_eq_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:36.77268+00:00
-- url     : https://prove2.me/submissions/bbf56326-696c-4fb3-a7ad-9527a1849017

import Mathlib
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivCoefNeZero
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompTensorHalf
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixReductionEqOfHalfIdempotentSubset
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Theorems.hex_da.hex_54.Thm_GlobalTheory_FlatVecSum_int_of_int_adj
import Theorems.hex_d5.hex_11.Thm_GlobalTheory_FlatVecSum_idem_orth
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_c4.hex_96.Thm_GlobalTheory_ExportSeries_Model_int_adj_of_int
import Theorems.hex_f1.hex_39.Thm_GlobalTheory_ExportSeries_RestrictHalfModel_isHalf_smul
import Theorems.hex_6b.hex_b8.Thm_GlobalTheory_ExportSeries_frMapAdj_smul
import Theorems.hex_5f.hex_97.Thm_GlobalTheory_ExportSeries_frMapO_smul
import Theorems.hex_17.hex_b2.Thm_GlobalTheory_ExportSeries_isHalf_smul
import Theorems.hex_1e.hex_d6.Thm_GlobalTheory_ExportSeries_isIntM_smul
import Theorems.hex_76.hex_1e.Thm_GlobalTheory_ExportSeries_isIntM_smul_cA
import Theorems.hex_1b.hex_9a.Thm_GlobalTheory_ExportSeries_toEAf_mem_intAf_of_idem
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ea.hex_78.Thm_GlobalTheory_IdemFin_toEAf_mem_intAf_of_idem
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_bb.hex_24.Thm_GlobalTheory_PlaceDatum_omegaG_congr
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_PlaceVec_frMapAdj_add
import Theorems.hex_d5.hex_51.Thm_GlobalTheory_RedHalfDrop_redM_sub_smul
import Theorems.hex_a1.hex_6b.Thm_GlobalTheory_RedHalfDrop_resS_eq_zero_of_mul
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_SplitLinear_Law_congr
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul
import Theorems.hex_6e.hex_d0.Thm_GlobalTheory_TwoStepModel_tensorHalf_apply
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_88.hex_5e.Thm_P2M_GlobalTheory_ExportSeries_frMapO_add__b1d43ca04c98
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (Vc Wc RealDat Face)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.FlatVecSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType GlobalTheory.ExportType GlobalTheory.ConjTwist
variable {D : D7} {S T : HSp D}
open GlobalTheory.ExportSeries.Model GlobalTheory.AdelicLatMove GlobalTheory.TwoStepModel
open Classical
namespace GlobalTheory.FlatVecSum
theorem _root_.solution {F : Frame S T} (hF : F.Good) {G : TypeDat D T.rank} {Q : Finset (Pl D.host.E)} (h : PlacesOK G.Pg Q)
    {ω : Reds D T.rank S.rank → ℂ} (hω : ∀ y y', (∀ PP ∈ Q, y PP = y' PP) → ω y = ω y') :
    F.datumFn G Q ω = tensorHalf (idem Q) (cA D (idem G.Pg))
      (fun x => if IsHalf (cA D (idem G.Pg)) x ∧ IsIntM (frMapAdj S T F.βS F.βT x) then
        omegaG G.levT G.muC (fun PP => redM PP (frMapAdj S T F.βS F.βT x)) else 0)
      (fun x => if IsHalf (idem Q) x ∧ IsIntM (frMapO S T F.βS F.βT x) then
        ω (fun PP => redM PP (frMapO S T F.βS F.βT x)) else 0) := by
  obtain ⟨hg, hq, -, og, oq⟩ := idem_orth h
  have hg' : cA D (idem G.Pg) * cA D (idem G.Pg) = cA D (idem G.Pg) := by rw [← RingHom.map_mul, hg]
  have hq' : cA D (idem Q) * cA D (idem Q) = cA D (idem Q) := by rw [← RingHom.map_mul, hq]
  funext x
  rw [tensorHalf_apply, show idem Q + cA D (idem G.Pg) = halfIdem G.Pg Q from add_comm _ _, Frame.datumFn]
  by_cases hx : IsHalf (halfIdem G.Pg Q) x
  swap
  · rw [if_neg hx, if_neg fun h => hx h.1, zero_mul, mul_zero]
  have hxe : cA D (idem G.Pg) • x + idem Q • x = x := by
    rw [← add_smul]
    exact Matrix.ext fun i j => hx i j
  have i1 := isHalf_smul hg' x
  have i2 := isHalf_smul hq x
  rw [if_pos hx, mul_one]
  by_cases hi : IsIntM (frMapO S T F.βS F.βT x)
  · have hj := int_adj_of_int hF hi
    have k1 : IsIntM (frMapAdj S T F.βS F.βT (cA D (idem G.Pg) • x)) := by
      rw [frMapAdj_smul]; exact isIntM_smul_cA hg' hj
    have k2 : IsIntM (frMapO S T F.βS F.βT (idem Q • x)) := by
      rw [frMapO_smul]; exact isIntM_smul hq hi
    rw [if_pos ⟨hx, hj⟩, if_pos ⟨hx, hi⟩, if_pos ⟨i2, k2⟩, if_pos ⟨i1, k1⟩, mul_comm]
    congr 1
    · refine hω _ _ fun PP hPP => ?_
      have e : frMapO S T F.βS F.βT (idem Q • x) =
          frMapO S T F.βS F.βT x - toEAf D (cA D (idem G.Pg)) • frMapO S T F.βS F.βT x := by
        rw [← frMapO_smul, eq_sub_iff_add_eq', ← frMapO_add', hxe]
      rw [e, GlobalTheory.RedHalfDrop.redM_sub_smul PP hi (toEAf_mem_intAf_of_idem hg')
        (GlobalTheory.RedHalfDrop.resS_eq_zero_of_mul (oq PP hPP).2 _ (oq PP hPP).1)]
    · refine GlobalTheory.PlaceDatum.omegaG_congr _ _ _ _ fun PP hPP => ?_
      have e : frMapAdj S T F.βS F.βT (cA D (idem G.Pg) • x) =
          frMapAdj S T F.βS F.βT x - toEAf D (cA D (idem Q)) • frMapAdj S T F.βS F.βT x := by
        rw [← frMapAdj_smul, eq_sub_iff_add_eq, ← GlobalTheory.PlaceVec.frMapAdj_add, hxe]
      rw [e, GlobalTheory.RedHalfDrop.redM_sub_smul PP hj (toEAf_mem_intAf_of_idem hq')
        (GlobalTheory.RedHalfDrop.resS_eq_zero_of_mul (og PP hPP).2 _ (og PP hPP).1)]
  · rw [if_neg (show ¬ (IsHalf (halfIdem G.Pg Q) x ∧ IsIntM (frMapO S T F.βS F.βT x)) from fun h => hi h.2), mul_zero]
    by_cases k2 : IsIntM (frMapO S T F.βS F.βT (idem Q • x))
    · rw [if_neg (show ¬ (IsHalf (cA D (idem G.Pg)) (cA D (idem G.Pg) • x) ∧
        IsIntM (frMapAdj S T F.βS F.βT (cA D (idem G.Pg) • x))) from fun k1 => hi ?_), mul_zero]
      rw [← hxe, frMapO_add']
      exact fun i j => add_mem (int_of_int_adj hF k1.2 i j) (k2 i j)
    · rw [if_neg fun h => k2 h.2, zero_mul]
end GlobalTheory.FlatVecSum
