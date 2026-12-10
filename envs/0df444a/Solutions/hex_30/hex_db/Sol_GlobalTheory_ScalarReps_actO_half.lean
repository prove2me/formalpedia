-- Prove2me | solution 1 for GlobalTheory.ScalarReps.actO_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:18:23.122666+00:00
-- url     : https://prove2.me/submissions/eb9214ae-d80f-48d8-b06c-e5bb61bb4c7c

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_3f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjHalfCosetRepsScalarDilation
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_2b.hex_a3.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_actO_eq
import Theorems.hex_30.hex_87.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemSum_sq
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_IsLogBounded_diagonal
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_88.hex_0e.Thm_GlobalTheory_MixModel_actO_eq
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fe.hex_d8.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_one__e361cb5c0c80
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ScalarReps
namespace GlobalTheory.ScalarReps
theorem _root_.solution {D : D7} (S T : HSp D) (Q : Finset (Pl D.host.E)) (e : AE D) (he : IsIdemSum e Q)
    (ϖ : 𝓞 D.host.E) (z : GA D S)
    (hz : mt S z = Matrix.diagonal (fun _ => e * incA D ((ϖ : D.host.E)⁻¹) + cA D e * cA D (incA D (ϖ : D.host.E)) +
      (1 - e - cA D e)))
    (w : WO S T) (hw : IsHalf (cA D e) w) : actO S T z⁻¹ 1 w = cA D (incA D (ϖ : D.host.E)) • w := by
  have h0 : e * cA D e = 0 := he.2
  have h1 : cA D e * cA D e = cA D e := by rw [← map_mul, Formalism.IndefR.Fin.LevelGroupLemmas.idemSum_sq he]
  rw [Formalism.IndefR.Fin.LevelGroupLemmas.actO_eq, inv_inv, Formalism.IndefR.Fin.LevelGroupLemmas.mt_one', Matrix.one_mul, hz]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  conv_lhs => rw [← hw i j]
  conv_rhs => rw [← hw i j]
  linear_combination (w i j * (incA D ((ϖ : D.host.E)⁻¹) - 1)) * h0 +
    (w i j * cA D (incA D (ϖ : D.host.E)) - w i j) * h1
end GlobalTheory.ScalarReps
