-- Prove2me | solution 1 for GlobalTheory.gl_list_product_perm_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:15:18.030158+00:00
-- url     : https://prove2.me/submissions/1225886f-ee79-468f-942e-73406fff0aca

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionExteriorProductAssocCommStatement
import Definitions.hex_98.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecompStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Theorems.hex_53.hex_72.Thm_GlobalTheory_GLqPerm_isChar_hcL
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_GLqPerm_hcL_perm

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
namespace GlobalTheory
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (L L' : List (Pc g)) (n : ℕ), n = degL L → (∀ p ∈ L, IsChar p.2) → IsChar (hcL L n) ∧ (L.Perm L' → hcL L n = hcL L' n) := by
  intro g _ L L' n hn hL
  subst hn
  exact ⟨GlobalTheory.GLqPerm.isChar_hcL L hL, fun h => GlobalTheory.GLqPerm.hcL_perm h hL _ rfl⟩
end GlobalTheory
