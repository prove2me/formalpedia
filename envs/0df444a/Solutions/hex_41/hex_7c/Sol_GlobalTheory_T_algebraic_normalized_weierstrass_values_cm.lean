-- Prove2me | solution 1 for GlobalTheory.T.algebraic_normalized_weierstrass_values_cm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:01:40.554161+00:00
-- url     : https://prove2.me/submissions/60a7d09e-e6b9-4ca1-863e-0d15d8363567

import Mathlib
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicNormalizedWeierstrassValuesCm
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_b7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicNormalizedWeierstrassValuesCmStatement
import Theorems.hex_a1.hex_bc.Thm_GlobalTheory_AlgebraicitySecondEisenstein_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : PeriodPair) (β Ω : ℂ), MulStable L β → β.im ≠ 0 → Ω ^ 12 = latDisc L → IsAlgebraic ℚ (s2 L / Ω ^ 2) ∧ ∀ (M : ℕ) (P : ℂ), 0 < M → (M : ℂ) * P ∈ L.lattice → IsAlgebraic ℚ (L.weierstrassP P / Ω ^ 2) ∧ IsAlgebraic ℚ (L.derivWeierstrassP P / Ω ^ 3) := by
  first | exact @GlobalTheory.AlgebraicitySecondEisenstein.main | (intros; apply GlobalTheory.AlgebraicitySecondEisenstein.main <;> all_goals assumption)
