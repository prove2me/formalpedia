-- Prove2me | solution 2 for GlobalTheory.FamilyTieProof.familyTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:00.33634+00:00
-- url     : https://prove2.me/submissions/61a02f63-d5e6-4d26-8e43-d91a05ee4526

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_6c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaVectorIsVacuumEvenRanksStatement
import Definitions.hex_cb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDetIdealSelfDualNormOneStatement
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddingsStatement
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyEqTensorPowerVacuum
import Theorems.hex_2f.hex_20.Thm_GlobalTheory_FamilyTieProof_std
import Theorems.hex_dd.hex_66.Thm_GlobalTheory_FamilyTieProof_genusOneVacuum_const_mul_modulusOne
import Theorems.hex_c9.hex_3e.Thm_GlobalTheory_FamilyTieProof_genusOneVacuum_indep_twoTorsionPoint
import Theorems.hex_95.hex_f7.Thm_GlobalTheory_FamilyTieProof_chiFac_mod1All
import Theorems.hex_fd.hex_72.Thm_GlobalTheory_MovedVacuum_isVacuum_movedThetaVacuum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.FamilyTieProof
namespace GlobalTheory.FamilyTieProof
theorem _root_.solution : GlobalTheory.ColNorms.FamilyTie := by
  intro D cc δ B χ ha hp hcc hδ hχ hY t0 ht N N' L L' hA
  have hc : StandardLatticesGL3.Crv D cc δ := ⟨hcc, hδ⟩
  have h0 := genusOneVacuum_indep_twoTorsionPoint hc B.t0 ht (std D cc δ B ha hp hcc hδ hY N N' hA.1 hA.2.1)
  exact genusOneVacuum_const_mul_modulusOne (chiFac_mod1All D χ hχ N N' L L' hA)
    (GlobalTheory.MovedVacuum.isVacuum_movedThetaVacuum D cc δ B t0 hc ht N N' L L' hA.2.2.1 hA.2.2.2 h0)
end GlobalTheory.FamilyTieProof
