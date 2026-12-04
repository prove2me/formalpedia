-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBASM.posB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:48:14.448484+00:00
-- url     : https://prove2.me/submissions/3142e27c-c973-49ba-adcd-38c69db8df74

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_e1.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPosCompactSupport
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Theorems.hex_b8.hex_36.Thm_Formalism_FourierDecayAlt_P_PBASM_psd_smul
import Theorems.hex_1f.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBASM_gN_psdC
import Theorems.hex_9c.hex_d3.Thm_Formalism_FourierDecayAlt_P_PBASM_gramLoc_top_psd
import Theorems.hex_95.hex_c6.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_psd_smul
import Theorems.hex_af.hex_0d.Thm_Formalism_FourierDecayAlt_P_DensitySumsAndDomination_psd_congr
import Theorems.hex_2e.hex_8a.Thm_Formalism_FourierDecayAlt_P_DensitySumsAndDomination_psd_smul
import Theorems.hex_ad.hex_df.Thm_Formalism_FourierDecayAlt_P_FiniteClassesPositiveSums_psd_congr
import Theorems.hex_23.hex_1a.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_psd_congr
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Jx7_psd_congr
import Theorems.hex_71.hex_f1.Thm_Formalism_FourierDecayAlt_P_Jx8_psd_congr
import Theorems.hex_85.hex_77.Thm_Formalism_FourierDecayAlt_P_Jx9_psd_congr
import Theorems.hex_e8.hex_ab.Thm_Formalism_FourierDecayAlt_P_MeanPositiveSemidefinite_psd_congr
import Theorems.hex_8e.hex_ff.Thm_Formalism_FourierDecayAlt_P_MeanPositiveSemidefinite_psd_smul
import Theorems.hex_e6.hex_bb.Thm_Formalism_FourierDecayAlt_P_PBB_psd_congr
import Theorems.hex_da.hex_8d.Thm_Formalism_FourierDecayAlt_P_PBCut_cutInside_of_built
import Theorems.hex_65.hex_02.Thm_Formalism_FourierDecayAlt_P_PBD_cutWord_of_adm
import Theorems.hex_ee.hex_d3.Thm_Formalism_FourierDecayAlt_P_PBL_psd_congr
import Theorems.hex_a9.hex_e1.Thm_Formalism_FourierDecayAlt_P_PBL_sizeAt_pos
import Theorems.hex_f6.hex_a8.Thm_Formalism_FourierDecayAlt_P_PositiveSemidefiniteClosure_psd_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ca.hex_d2.Thm_Formalism_FourierDecayAlt_P_RecursionWithDensities_A1_psd_congr
import Theorems.hex_af.hex_a6.Thm_Formalism_FourierDecayAlt_P_RecursionWithDensities_B1_psd_congr
import Theorems.hex_e2.hex_e7.Thm_Formalism_FourierDecayAlt_P_RecursionWithDensities_B1_psd_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBASM
theorem _root_.solution (hA : P5.ThmPActualCpt) (hFP : ModuleFormPositivity.FormPosCpt) : PosB := by
  intro Cb
  refine ⟨0, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S p f χ A₀ hB F hF v ε hε i hi w Y
  change i ≤ S.G.r + 1 at hi
  have hB' := hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGo, -⟩ := hB'
  rcases Nat.lt_or_ge i (S.G.r + 1) with hlt | hge
  · have hj : i ≤ S.G.r := by omega
    have hCI := PBCut.cutInside_of_built hB
    have hw := PBD.cutWord_of_adm S hGo hCI w v
    have hpsd := gN_psdC hA hFP hB F hF v ε hε i hj (w.1 v) hw Y
    have hsa := PBL.sizeAt_pos S hGo v (w.1 v) ⟨w, rfl⟩
    refine PBL.psd_congr (fun x _ y _ => ?_) (psd_smul Y _ _ hsa.le hpsd)
    show (S.sizeAt v (w.1 v) : ℂ) * KB.gN (PBL.setC S p F) v ε i (w.1 v) x y = _
    unfold KB.gN
    have : ((PBL.setC S p F).sizeAt v (w.1 v) : ℂ) = (S.sizeAt v (w.1 v) : ℂ) := rfl
    rw [this]
    have hne : (S.sizeAt v (w.1 v) : ℂ) ≠ 0 := by exact_mod_cast hsa.ne'
    field_simp
  · have hi' : i = S.G.r + 1 := by omega
    subst hi'
    exact gramLoc_top_psd hB F v ε (w.1 v) Y
end Formalism.FourierDecayAlt.P.PBASM
