-- Prove2me | solution 1 for N4Code.exists_optimal_code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:23.568801+00:00
-- url     : https://prove2.me/submissions/e07daa7b-2ce1-4fee-821a-8ad51062459b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (n : ℕ) (ε : ℝ) : ∃ C : Code n, OptimalAt C ε := by
  rcases Finset.exists_max_image (Finset.univ : Finset (Code n)) (fun C => lambda C ε)
    Finset.univ_nonempty with ⟨C, _, hC⟩
  refine ⟨C, ?_⟩
  intro D
  exact hC D (Finset.mem_univ D)
end N4Code
