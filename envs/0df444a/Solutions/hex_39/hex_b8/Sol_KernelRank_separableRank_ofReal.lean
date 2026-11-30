-- Prove2me | solution 1 for KernelRank.separableRank_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T02:45:00.136808+00:00
-- url     : https://prove2.me/submissions/9ecb7e4a-442d-4a90-a7b0-c078ed4a5143

import Definitions.hex_7f.hex_29.Def_KernelRankLean_RowSpan
import Definitions.hex_a7.hex_dc.Def_KernelRankLean_Complexification
import Theorems.hex_9a.hex_2c.Thm_KernelRank_separableRank_ofReal_le
import Theorems.hex_24.hex_75.Thm_KernelRank_finiteDimensional_rowSpan_ofReal
import Theorems.hex_24.hex_60.Thm_KernelRank_finrank_rowSpan_ofReal
import Theorems.hex_4f.hex_61.Thm_KernelRank_finiteDimensional_rowSpan_of_isSumOfProducts
import Theorems.hex_c8.hex_e7.Thm_KernelRank_finrank_rowSpan_le_of_isSumOfProducts
import Theorems.hex_2b.hex_2f.Thm_KernelRank_separableRank_eq_finrank_rowSpan


set_option autoImplicit true
open KernelRank
variable {α : Type*}
namespace KernelRank
theorem _root_.solution (K : (Fin 2 → α) → ℝ) :
    separableRank (fun z => (K z : ℂ)) = separableRank K := by
  refine le_antisymm (separableRank_ofReal_le K) ?_
  refine le_iInf₂ fun N hN => ?_
  let := finiteDimensional_rowSpan_of_isSumOfProducts hN
  let := finiteDimensional_rowSpan_ofReal K
  rw [separableRank_eq_finrank_rowSpan, finrank_rowSpan_ofReal]
  exact_mod_cast finrank_rowSpan_le_of_isSumOfProducts hN
end KernelRank
