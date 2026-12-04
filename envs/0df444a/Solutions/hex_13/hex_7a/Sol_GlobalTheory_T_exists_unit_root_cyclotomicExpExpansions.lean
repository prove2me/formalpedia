-- Prove2me | solution 1 for GlobalTheory.T.exists_unit_root_cyclotomicExpExpansions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:34:08.621944+00:00
-- url     : https://prove2.me/submissions/633e3d64-a3dc-46c8-8163-909188efbe34

import Mathlib
import Definitions.hex_c5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitRootCyclotomicExpExpansions
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_81.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitRootCyclotomicExpExpansionsStatement
import Theorems.hex_c6.hex_19.Thm_GlobalTheory_WachExp_exists_locExp_expAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l), l ≠ 2 → (∃ ζ : ↥LL.1, IsPrimitiveRoot ζ l) → ∃ (u : ℤ_[l]ˣ) (c : ℤ_[l]) (ζ : ↥(OL LL)) (jj : ℕ → PowerSeries ↥(OL LL) →+* PowerSeries ↥LL.1), (u : ℤ_[l]) = 1 + (l : ℤ_[l]) * c ∧ IsUnit c ∧ IsPrimitiveRoot ζ l ∧ ζ - 1 ∈ maximalIdeal ↥(OL LL) ∧ ∀ b ∈ Finset.Ioo 0 l, IsLocExp l ↥(OL LL) ↥LL.1 (OL LL).val.toRingHom (ζ ^ b - 1) (u : ℤ_[l]) (jj b) ∧ IsExpAt (OL LL).val.toRingHom (ζ ^ b) (jj b) := by
  first | exact @GlobalTheory.WachExp.exists_locExp_expAt | exact GlobalTheory.WachExp.exists_locExp_expAt | (intros; apply GlobalTheory.WachExp.exists_locExp_expAt <;> assumption)
end _root_.GlobalTheory.T
