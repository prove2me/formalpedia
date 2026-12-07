-- Prove2me | solution 2 for GlobalTheory.T.mediumInert_smallInert_lengthBound_tabX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:57:12.211242+00:00
-- url     : https://prove2.me/submissions/8e704ddb-0f50-4e5a-bfff-2a444adf845a

import Mathlib
import Definitions.hex_34.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableRowsCDAdmissible
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableRowsCDAdmissibleStatement
import Theorems.hex_65.hex_db.Thm_GlobalTheory_NLink_localBoundTable_rowsCD_admissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (HW : HWOf D.loc) (X : KillingConditions.HubData D) (R : KillingConditions.RowK) (C : ℝ), KillingConditions.DataAD L HW X R → R.Le C → TwistedPlaces.MediumInertPrimeLengthBound L (tabX L X) C ∧ TwistedPlaces.SmallInertPrimeSmallOrderLengthBound L (tabX L X) C := by
  first | exact @GlobalTheory.NLink.localBoundTable_rowsCD_admissible | exact GlobalTheory.NLink.localBoundTable_rowsCD_admissible | (intros; apply GlobalTheory.NLink.localBoundTable_rowsCD_admissible <;> assumption)
end _root_.GlobalTheory.T
