-- Prove2me | solution 1 for GlobalTheory.CMModel.LatticeJInt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:50:25.462731+00:00
-- url     : https://prove2.me/submissions/bff87f3b-0cbb-42cc-91a4-571cd474edff

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_45.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJInvariantOfComplexMultiplication
import Definitions.hex_51.hex_63.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModLatTau
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_86.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJOfNonrealMultiplier
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ad.hex_63.Thm_GlobalTheory_JInt_main
import Theorems.hex_c6.hex_64.Thm_GlobalTheory_Published_latticeCurve_j_eq
import Theorems.hex_2c.hex_5b.Thm_ReciprocityTheory_ChartRestriction_L1_jInv_eq_jT
import Theorems.hex_ad.hex_3a.Thm_ReciprocityTheory_ChartRestriction_L1_latTau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
open GlobalTheory GlobalTheory.CMModel GlobalTheory.CMModel.LatticeJInt
namespace GlobalTheory.CMModel.LatticeJInt
theorem _root_.solution : ∀ (L : PeriodPair) (β : ℂ), MulStable L β → β.im ≠ 0 →
    _root_.IsIntegral ℤ (latticeCurve L).j := by
  intro L β hβ him
  obtain ⟨c, τ, hτ⟩ := ReciprocityTheory.ChartRestriction.L1.latTau L
  have hj := GlobalTheory.JInt.main L c τ β hτ hβ him
  rw [← ReciprocityTheory.ChartRestriction.L1.jInv_eq_jT hτ] at hj
  rw [latticeCurve_j_eq]
  exact hj
end GlobalTheory.CMModel.LatticeJInt
