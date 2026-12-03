-- Prove2me | solution 1 for Formalism.L2.Col.hcnt_cast_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:58.84663+00:00
-- url     : https://prove2.me/submissions/f641d10e-5503-447a-9e1f-223c57ad3059

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
namespace Formalism.L2.Col
theorem _root_.solution (q n i : ℕ) (hq : 1 ≤ q) (hi : i ≤ n) :
    ((∏ j : Fin i, (q ^ n - q ^ (j : ℕ)) : ℕ) : ℤ) = ∏ j ∈ Finset.range i, ((q : ℤ) ^ n - (q : ℤ) ^ j) := by
  rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun j => (((q ^ n - q ^ j : ℕ)) : ℤ)) i]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hj : j ≤ n := by have := Finset.mem_range.1 hj; omega
  rw [Nat.cast_sub (Nat.pow_le_pow_right hq hj), Nat.cast_pow, Nat.cast_pow]
end Formalism.L2.Col
