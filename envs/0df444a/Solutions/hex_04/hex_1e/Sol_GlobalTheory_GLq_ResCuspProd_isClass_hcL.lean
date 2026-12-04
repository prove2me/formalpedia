-- Prove2me | solution 1 for GlobalTheory.GLq.ResCuspProd.isClass_hcL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:16:22.045719+00:00
-- url     : https://prove2.me/submissions/5445d1ad-6672-4e00-9831-4841c5dbecda

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_52.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MackeyFormulaHarishChandraRestrictionInductionStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset
import Theorems.hex_0c.hex_87.Thm_GlobalTheory_GLq_ResCuspProd_isClass_hcT
import Theorems.hex_cd.hex_ef.Thm_GlobalTheory_GLq_hcL_cons


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ResCuspProd
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.ResCuspProd
theorem _root_.solution (L : List (Pc g)) (n : ℕ) : IsClass (hcL L n) := by
  cases L with
  | nil => intro x y; rfl
  | cons p L =>
    rw [hcL_cons]
    unfold hc
    exact isClass_hcT _ _ _ _
end GlobalTheory.GLq.ResCuspProd
