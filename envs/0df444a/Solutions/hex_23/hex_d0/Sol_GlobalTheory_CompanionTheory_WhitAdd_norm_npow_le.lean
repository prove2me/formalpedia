-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitAdd.norm_npow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:49.384739+00:00
-- url     : https://prove2.me/submissions/4362bbd7-2ce8-4a95-b926-ae416a524324

import Mathlib
import Definitions.hex_3c.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_DictKAOfParts
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilSchrodingerRealParameter
import Definitions.hex_6f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumDoubledOfSchrodingerFormulasStatement
import Definitions.hex_85.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanParametersAddCharUniqueStatement
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PureFiniteAdelicTestFunctionContinuousCompact
import Definitions.hex_66.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingHolds
import Definitions.hex_45.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateOfWhittaker
import Definitions.hex_f6.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditivity
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_CompanionTheory_WhitAdd_height_pos
import Theorems.hex_99.hex_65.Thm_GlobalTheory_CompanionTheory_WhitAdd_height_ratio
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_12.hex_5f.Thm_Formalism_L2_Th1_A_Q2_npow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_4b.hex_d6.Thm_GlobalTheory_Doubling_norm_npow
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_LFun_norm_npow
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitAdd
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.IwaAd
variable {D : D7} {n : ℕ}
namespace GlobalTheory.CompanionTheory.WhitAdd
theorem _root_.solution {H : G D n → ℝ≥0} (hH : IsHeight H) (g : G D n) (t : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖npow (H (x * g)) t‖ ≤ M * ‖npow (H x) t‖ := by
  obtain ⟨C, hC, hb⟩ := height_ratio hH g
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  refine ⟨C ^ |t.re|, (Real.rpow_pos_of_pos hC0 _).le, fun x => ?_⟩
  have ha : (0 : ℝ) < H (x * g) := NNReal.coe_pos.2 (height_pos hH _)
  have hx : (0 : ℝ) < H x := NNReal.coe_pos.2 (height_pos hH _)
  rw [norm_npow (height_pos hH _), norm_npow (height_pos hH _)]
  obtain ⟨h1, h2⟩ := hb x
  rcases le_total 0 t.re with h | h
  · rw [abs_of_nonneg h, ← Real.mul_rpow hC0.le hx.le]
    exact Real.rpow_le_rpow ha.le h1 h
  · rw [abs_of_nonpos h]
    have h3 : (H x : ℝ) * C⁻¹ ≤ H (x * g) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hC0]; linarith
    have h4 : (H (x * g) : ℝ) ^ t.re ≤ ((H x : ℝ) * C⁻¹) ^ t.re :=
      Real.antitoneOn_rpow_Ioi_of_exponent_nonpos h (Set.mem_Ioi.2 (mul_pos hx (inv_pos.2 hC0))) (Set.mem_Ioi.2 ha) h3
    rw [Real.mul_rpow hx.le (inv_pos.2 hC0).le, Real.inv_rpow hC0.le, ← Real.rpow_neg hC0.le] at h4
    linarith [h4, mul_comm ((H x : ℝ) ^ t.re) (C ^ (-t.re))]
end GlobalTheory.CompanionTheory.WhitAdd
