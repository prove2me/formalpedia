-- Prove2me | solution 1 for GlobalTheory.chartPull_isPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:21:38.015343+00:00
-- url     : https://prove2.me/submissions/9d408b49-9a27-4de5-b1dd-c0049d9c2680

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedPDivGroupChartOfIsConnStatement
import Definitions.hex_89.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupFormalLawCoordinatesStatement
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawOfIsLawOfStatement
import Definitions.hex_b9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMapOfAddFormalGroupLawEvalPointsStatement
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedExtensionOfSeriesPairStatement
import Definitions.hex_05.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationOfSeriesPairsStatement
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFormalGroupLawCoboundaryOneEqZeroStatement
import Definitions.hex_38.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalAtNilpotentXEqCoordinate
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogReducesStatement
import Definitions.hex_97.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPullbackTeichmullerLift
import Definitions.hex_16.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstZero
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapExists
import Definitions.hex_1b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionMap
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittModuleFreeFiniteOfReduction
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfZero
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModNoPTorsion
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDual
import Definitions.hex_40.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMapStatement
import Definitions.hex_1d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePowerSeriesSemilinearPDivGroupHomChaStatement
import Definitions.hex_fb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearPDivGroupHomChartConstantCoeffSubstStatement
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupChartSemilinearHomIsFormalGrouStatement
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationNaturalSemilinearStatement
import Definitions.hex_2a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithmsStatement
import Definitions.hex_80.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedDieudonneFunctorQuasiLogarithms
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_f9.hex_89.Thm_GlobalTheory_FlagTan_frMap_id
import Theorems.hex_31.hex_ae.Thm_GlobalTheory_Katz_frMap_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory
theorem _root_.solution {k : Type} [Field k] [CharP k p] [PerfectRing k p] {G H : PDivGroup p k} {d e : ℕ}
    (c : Chart G d) (c' : Chart H e) {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k}
    {ν : Fin e → MvPowerSeries (Fin e ⊕ Fin e) k} (hμ : IsLaw μ) (hν : IsLaw ν) (f : G ⟶ H)
    (φ : Fin e → MvPowerSeries (Fin d) k) (hφ : c.IsMapOf c' f φ) (m : Mod p hν → Mod p hμ)
    (hm : IsChartPull c' c hν hμ (SemiHom.ofHom f) m) : KatzF.IsPull p hμ hν φ m := by
  intro x
  obtain ⟨g, hg, hmg⟩ := hm φ (fun n j => hφ n j) x
  refine ⟨g, ?_, hmg⟩
  rw [hg, frMap_id, MvPowerSeries.map_id, RingHom.id_apply]
end GlobalTheory
