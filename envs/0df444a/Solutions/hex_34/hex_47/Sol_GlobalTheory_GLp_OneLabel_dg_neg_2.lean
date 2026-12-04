-- Prove2me | solution 2 for GlobalTheory.GLp.OneLabel.dg_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:18:55.820434+00:00
-- url     : https://prove2.me/submissions/8469f369-dd16-43c8-b544-2842d9c01410

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_f6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariantStatement
import Definitions.hex_f6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CartanDecomposition
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducible
import Theorems.hex_53.hex_bf.Thm_GlobalTheory_GLp_OneLabel_dg_mul_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.OneLabel
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
namespace GlobalTheory.GLp.OneLabel
theorem _root_.solution (a : Fin n → ℤ) : dg g (-a) = (dg g a)⁻¹ := eq_inv_of_mul_eq_one_right (dg_mul_neg a)
end GlobalTheory.GLp.OneLabel
