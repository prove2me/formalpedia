-- Prove2me | solution 1 for PI.QnHermHaar.qnHermHaar_of_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:05.681506+00:00
-- url     : https://prove2.me/submissions/fe83e982-8c70-4a55-99ee-d2678b80e936

import Definitions.hex_0f.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_RepresentsTransferOneOne
import Definitions.hex_4e.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_RestrictedGramHermitianInvolution
import Definitions.hex_7f.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_ElementaryGeneratorPreservesTest
import Definitions.hex_d8.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_ElementaryGeneratorAdjoint
import Definitions.hex_e3.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_Assemble
import Theorems.hex_44.hex_a5.Thm_PI_QnHermHaar_conjugate_x_relation
import Theorems.hex_f9.hex_ce.Thm_PI_QnHermHaar_conjugate_y_relation
import Theorems.hex_5c.hex_7b.Thm_PI_QnHermHaar_elementary_generator_adjoint
import Theorems.hex_00.hex_b1.Thm_PI_QnHermHaar_elementary_generator_preserves_test
import Theorems.hex_93.hex_71.Thm_PI_QnHermHaar_glue_holds_var
import Theorems.hex_e4.hex_ab.Thm_PI_QnHermHaar_multiplication_preserves_test
import Theorems.hex_27.hex_7c.Thm_PI_QnHermHaar_qnHermHaar_of
import Theorems.hex_80.hex_c9.Thm_PI_QnHermHaar_restricted_gram_hermitian_involution
import Theorems.hex_8f.hex_f3.Thm_PI_QnHermHaar_test_function_pairing_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.QnHermHaar
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
namespace PI.QnHermHaar
theorem _root_.solution (hA : HermAlgFrom) :
    RdSkew → StarMinor → ContractionsCovariant → MoveVec → MoveCov → YLeibniz → EabGlLev → EabPres → HermHaar :=
  qnHermHaar_of hA elementary_generator_adjoint elementary_generator_preserves_test multiplication_preserves_test test_function_pairing_integral conjugate_y_relation conjugate_x_relation restricted_gram_hermitian_involution glue_holds_var
end PI.QnHermHaar
