-- Prove2me | solution 1 for GlobalTheory.T.harishChandraSeriesWeight_squarefree_label_gelfandGraev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:13:13.981059+00:00
-- url     : https://prove2.me/submissions/f8338330-44bd-479e-b9d1-3fa5faa1f839

import Mathlib
import Definitions.hex_01.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightSquarefreeLabelGelfandG
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightSquarefreeLabelGelfandGStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_15.hex_0d.Thm_GlobalTheory_Adopt_harishChandraSeriesWeight_squarefree_label_gelfandGraev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (L : LabelDatum g), 5 ≤ g → Green → ∀ (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (n : ℕ) (f : (ZMod g)[X]), f.Monic → f.natDegree = n → f.coeff 0 ≠ 0 → Squarefree f → wtC L (eU g n ψ) f = 1 / ((UniqueFactorizationMonoid.normalizedFactors f).map (fun P => (g : ℝ) ^ P.natDegree - 1)).prod := by
  first | exact @GlobalTheory.Adopt.harishChandraSeriesWeight_squarefree_label_gelfandGraev | exact GlobalTheory.Adopt.harishChandraSeriesWeight_squarefree_label_gelfandGraev | (intros; apply GlobalTheory.Adopt.harishChandraSeriesWeight_squarefree_label_gelfandGraev <;> assumption)
end _root_.GlobalTheory.T
