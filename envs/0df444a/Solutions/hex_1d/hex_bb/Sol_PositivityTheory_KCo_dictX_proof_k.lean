-- Prove2me | solution 1 for PositivityTheory.KCo.dictX_proof_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:22:33.316979+00:00
-- url     : https://prove2.me/submissions/77efe604-bc0f-43b0-8498-94c52b41a05f

import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_71.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_DictXOfK
import Definitions.hex_0e.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ItemsKcoinvPfDict
import Theorems.hex_ff.hex_b4.Thm_PositivityTheory_KCo_action_uniqueness
import Theorems.hex_ca.hex_e7.Thm_PositivityTheory_KCo_adjoint_statement
import Theorems.hex_bc.hex_3c.Thm_PositivityTheory_KCo_cyclicity
import Theorems.hex_a8.hex_71.Thm_PositivityTheory_KCo_dictX_of_k
import Theorems.hex_ea.hex_01.Thm_PositivityTheory_KCo_model_existence
import Theorems.hex_37.hex_e7.Thm_PositivityTheory_KCo_section_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.KCo
namespace PositivityTheory.KCo
theorem _root_.solution : _root_.PositivityTheory.KCo.DictX_k := _root_.PositivityTheory.KCo.dictX_of_k model_existence cyclicity adjoint_statement section_statement action_uniqueness
end PositivityTheory.KCo
