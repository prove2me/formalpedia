-- Prove2me | solution 1 for GlobalTheory.T.fractionField_isAlgebraic_adjoin_jInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:15:15.344101+00:00
-- url     : https://prove2.me/submissions/fd4c8211-c11e-40d0-87f0-db73bc047287

import Mathlib
import Definitions.hex_da.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldIsAlgebraicAdjoinJInvariant
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_01.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldIsAlgebraicAdjoinJInvariantStatement
import Theorems.hex_8b.hex_07.Thm_GlobalTheory_FN_frac_isAlgebraic_adjoin_j


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Frac Ω ε) (a : GlobalTheory.FN.ring ε.range), (a : ℍ → ℂ) = jT → ∀ f : T.K, IsAlgebraic (IntermediateField.adjoin Ω {T.io a}) f := by
  first | exact @GlobalTheory.FN.frac_isAlgebraic_adjoin_j | exact GlobalTheory.FN.frac_isAlgebraic_adjoin_j | (intros; apply GlobalTheory.FN.frac_isAlgebraic_adjoin_j <;> assumption)
end _root_.GlobalTheory.T
