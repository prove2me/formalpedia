-- Prove2me | solution 1 for GlobalTheory.T.exists_irr_pairs_char_prod_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:11:56.946403+00:00
-- url     : https://prove2.me/submissions/62f0fba1-2888-49e9-86e8-cd79deb3ee62

import Mathlib
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsListProd
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsListProdStatement
import Theorems.hex_70.hex_8b.Thm_GlobalTheory_GLm_ProdChar_exists_list_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G₁ G₂ : Type) [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂] (Φ : G₁ × G₂ → ℂ), IsChar Φ → ∃ L : List ((G₁ → ℂ) × (G₂ → ℂ)), (∀ p ∈ L, IsIrr p.1 ∧ IsIrr p.2) ∧ ∀ x y, Φ (x, y) = (L.map fun p => p.1 x * p.2 y).sum := by
  first | exact @GlobalTheory.GLm.ProdChar.exists_list_prod | exact GlobalTheory.GLm.ProdChar.exists_list_prod | (intros; apply GlobalTheory.GLm.ProdChar.exists_list_prod <;> assumption)
end _root_.GlobalTheory.T
