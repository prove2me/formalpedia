-- Prove2me | solution 1 for GlobalTheory.Dec.psiAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:37:59.54296+00:00
-- url     : https://prove2.me/submissions/2a4a121e-7bd4-4360-ab19-41e8055236c8

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
import Theorems.hex_d6.hex_8d.Thm_GlobalTheory_Dec_psiAnalytic_of_psBasic
import Theorems.hex_35.hex_72.Thm_GlobalTheory_T_psi_holomorphic_near_positive_matrices_at_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Formalism.MainNotions.S Formalism.REAL
open scoped InnerProductSpace ComplexOrder ContDiff Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec
open PsiAn
namespace GlobalTheory.Dec
theorem _root_.solution : PsiAnalytic := psiAnalytic_of_psBasic GlobalTheory.T.psi_holomorphic_near_positive_matrices_at_one
end GlobalTheory.Dec
