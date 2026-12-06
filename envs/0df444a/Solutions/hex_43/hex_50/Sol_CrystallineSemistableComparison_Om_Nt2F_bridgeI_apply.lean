-- Prove2me | solution 1 for CrystallineSemistableComparison.Om.Nt2F.bridgeI_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:32:11.436473+00:00
-- url     : https://prove2.me/submissions/b6d4fb30-1b5c-4d72-8cf5-a076023e5134

import Mathlib
import Definitions.hex_fa.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_BridgeLApply
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_cc.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechFormsAddSmulStatement
import Definitions.hex_fc.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechBijectiveStatement
import Definitions.hex_86.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechSmulStatement
import Definitions.hex_b3.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_FormCochPullPf
import Definitions.hex_25.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PfPull
import Definitions.hex_c7.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_FormToCOBijectiveI
import Theorems.hex_2e.hex_b0.Thm_CrystallineSemistableComparison_Om_Cech_formToCO_bijective
import Theorems.hex_52.hex_e8.Thm_CrystallineSemistableComparison_Om_Cech_formToCO_smul
import Theorems.hex_cc.hex_ef.Thm_GlobalTheory_CompanionTheory_OmBridge_formToCO_smul
import Theorems.hex_61.hex_d2.Thm_GlobalTheory_CompanionTheory_OmCech_formToCO_bijective
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.CechDR GlobalTheory.HodgeCoh
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Nt2F
open CrystallineSemistableComparison.Om.Glob CrystallineSemistableComparison.Om.Cech CrystallineSemistableComparison.Om.Nt2
namespace CrystallineSemistableComparison.Om.Nt2F
theorem _root_.solution (hB : type_of% (@CrystallineSemistableComparison.Om.Cech.formToCO_bijective _)) (hS : type_of% (@CrystallineSemistableComparison.Om.Cech.formToCO_smul _))
    {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (U : Pb.Cov q) (a j : ℕ)
    (y : (formCos q U.U a).cx.H j) : bridgeI hB hS q U a j y = formToCO q U.U a j y := rfl
end CrystallineSemistableComparison.Om.Nt2F
