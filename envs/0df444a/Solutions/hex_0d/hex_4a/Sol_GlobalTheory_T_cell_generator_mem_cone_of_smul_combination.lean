-- Prove2me | solution 1 for GlobalTheory.T.cell_generator_mem_cone_of_smul_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:44:22.683286+00:00
-- url     : https://prove2.me/submissions/9cf5bdc4-9340-4392-9948-cd97c6733b78

import Mathlib
import Definitions.hex_42.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorMemConeOfSmulCombination
import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorMemConeOfSmulCombinationStatement
import Theorems.hex_83.hex_75.Thm_GlobalTheory_PolFan_cell_gen_mem_cone_of_smul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] (bar : O → O) (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X]
    [Module.Finite O X] {m m' : ℕ} (δ : Fin m → LinearMap.BilinForm ℤ X) (γ : Fin m' → LinearMap.BilinForm ℤ X)
    (i : Fin m) (k : ℕ) (a : Fin m' → ℕ), IsCell bar φ δ → IsCell bar φ γ → 0 < k → k • δ i = ∑ j, a j • γ j →
    ∀ j, 0 < a j → ∃ (k' : ℕ) (b : Fin m → ℕ), 0 < k' ∧ k' • γ j = ∑ l, b l • δ l := by
  first | exact @GlobalTheory.PolFan.cell_gen_mem_cone_of_smul | exact GlobalTheory.PolFan.cell_gen_mem_cone_of_smul | (intros; apply GlobalTheory.PolFan.cell_gen_mem_cone_of_smul <;> assumption)
end _root_.GlobalTheory.T
