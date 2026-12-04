-- Prove2me | solution 1 for Formalism.L2.Col.nz_coarse_two_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:05:58.672294+00:00
-- url     : https://prove2.me/submissions/b62b3124-e0a6-4784-8266-78fafb69933c

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_6a.hex_ed.Thm_Formalism_L2_Col_nz_coarse_two
import Theorems.hex_d0.hex_e0.Thm_Formalism_L2_Col_nz_ge_of_fix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
variable {κ K : Type} [CommRing κ] [Field K]
namespace Formalism.L2.Col
theorem _root_.solution {a b : ℕ} (hn : n ≤ a + b) (s : Equiv.Perm (Fin n)) (hfix : ∀ x : Fin n, x.val < a → s x = x)
    (x : Fin n) : coarse a [b] (s x).val = coarse a [b] x.val := by
  rw [nz_coarse_two (lt_of_lt_of_le (s x).2 hn), nz_coarse_two (lt_of_lt_of_le x.2 hn)]
  have := nz_ge_of_fix s hfix x
  by_cases h : x.val < a
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
end Formalism.L2.Col
