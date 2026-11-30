-- Prove2me | solution 1 for UpperTheory.Esk.automorphy_factor_kernel_algebra_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:24:33.323768+00:00
-- url     : https://prove2.me/submissions/b515f619-cb03-442e-a4e9-aa499714ac28

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_33.hex_7e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ARpowHalfSq
import Definitions.hex_87.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_BNeg
import Definitions.hex_40.hex_2d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorKernelAlgebraProof
import Theorems.hex_47.hex_ba.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_p1
import Theorems.hex_64.hex_e5.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_p2
import Theorems.hex_c5.hex_e0.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_p3
import Theorems.hex_69.hex_24.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_p4
import Theorems.hex_8b.hex_e4.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_p5
import Theorems.hex_92.hex_ac.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_p6
import Theorems.hex_04.hex_72.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_p7
import Theorems.hex_7e.hex_73.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_p8
import Theorems.hex_c3.hex_f2.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_p9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open AutomorphyFactorLemmas
namespace UpperTheory.Esk
theorem _root_.solution : B1b :=
  ⟨p1, p2, p3, p4, p5, fun k z w hk => p6 k z w hk, p7, p8, p9⟩
end UpperTheory.Esk
