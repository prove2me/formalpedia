-- Prove2me | solution 2 for GlobalTheory.T.localBoundTableAllPrimes_sizeConditionFive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:57:40.681178+00:00
-- url     : https://prove2.me/submissions/61028ae7-7e61-48c3-904f-bdc98b3e7f98

import Mathlib
import Definitions.hex_42.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesSizeConditionFive
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_bc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesSizeConditionFiveStatement
import Theorems.hex_94.hex_38.Thm_GlobalTheory_NLink_adm5_tab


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
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (X : KillingConditions.HubData D) (C : ℝ) (tf : TwistedPlaces.Tab L), Concl L P X C → TwistedPlaces.adm5 L (tab L X tf C) C := by
  first | exact @GlobalTheory.NLink.adm5_tab | exact GlobalTheory.NLink.adm5_tab | (intros; apply GlobalTheory.NLink.adm5_tab <;> assumption)
end _root_.GlobalTheory.T
