-- Prove2me | solution 1 for GlobalTheory.T.exists_real_unit_not_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:42:04.008609+00:00
-- url     : https://prove2.me/submissions/c6ea6be3-fe89-4667-a394-04bb2b3bc17e

import Mathlib
import Definitions.hex_22.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealUnitNotRootOfUnity
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_85.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealUnitNotRootOfUnityStatement
import Theorems.hex_89.hex_43.Thm_GlobalTheory_UnipKill_exists_real_unit_infinite_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], 1 < Module.finrank ℚ E / 2 → ∃ u : (𝓞 E)ˣ, cc (u : E) = u ∧ ∀ n : ℕ, 0 < n → (u : E) ^ n ≠ 1 := by
  first | exact @GlobalTheory.UnipKill.exists_real_unit_infinite_order | exact GlobalTheory.UnipKill.exists_real_unit_infinite_order | (intros; apply GlobalTheory.UnipKill.exists_real_unit_infinite_order <;> assumption)
end _root_.GlobalTheory.T
