-- Prove2me | solution 1 for GlobalTheory.SumSize.OppConj.archimedean_sum_size_opposite_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T02:46:21.207484+00:00
-- url     : https://prove2.me/submissions/169672cf-e68e-4aff-8b11-e56f9062808e

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_7f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteRowOfDictionaryDepth
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_94.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_KernelConjMeanPairingStandardKType
import Definitions.hex_08.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteRowOfDictionaryDepthStatement
import Definitions.hex_c5.hex_e7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ArchimedeanSumSizeOppositeConjugate
import Theorems.hex_40.hex_ef.Thm_GlobalTheory_SumSize_OppConj_infRowK_of
import Theorems.hex_47.hex_af.Thm_GlobalTheory_T_conj_mean_kernel_pairing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.SumSize.OppConj
open GlobalTheory GlobalTheory.SumSize GlobalTheory.SumSize.OppConj
namespace GlobalTheory.SumSize.OppConj
theorem _root_.solution : _root_.GlobalTheory.FunPr.ThetaLocalInputs → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → InfRowK :=
  fun hP hI hD hDp => infRowK_of (_root_.GlobalTheory.T.conj_mean_kernel_pairing hP hI hD hDp)
end GlobalTheory.SumSize.OppConj
