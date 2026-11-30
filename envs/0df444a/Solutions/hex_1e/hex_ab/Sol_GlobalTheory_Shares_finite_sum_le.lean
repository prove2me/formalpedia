-- Prove2me | solution 1 for GlobalTheory.Shares.finite_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:03:23.225132+00:00
-- url     : https://prove2.me/submissions/89e18659-0552-4701-8be3-b47fcfa4d72e

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardExponentsAndChooseRatioBoundsPairStatement
import Definitions.hex_3a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsValueBasisInSpanningFormsStatement
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShareRhoROfAnFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares
namespace GlobalTheory.Shares
theorem _root_.solution (D a : ℕ) : {α : Fin D → ℕ | ∑ i, α i ≤ a}.Finite := by
  refine (Set.Finite.pi' (fun _ : Fin D => Set.finite_Iic a)).subset ?_
  intro α hα i
  exact (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hα
end GlobalTheory.Shares
