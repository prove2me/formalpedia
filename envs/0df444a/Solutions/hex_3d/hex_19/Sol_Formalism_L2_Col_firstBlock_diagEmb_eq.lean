-- Prove2me | solution 1 for Formalism.L2.Col.firstBlock_diagEmb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:11:58.768919+00:00
-- url     : https://prove2.me/submissions/dd89e737-2945-4741-8b07-7a44e6751820

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_76.hex_59.Thm_Formalism_L2_Col_blockZero_val
import Theorems.hex_39.hex_97.Thm_Formalism_L2_Col_diagEmb_mem_blockUT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (h : r ≤ n) (bl : List ℕ) (g : GL (Fin r) κ) :
    blk0 n κ h bl ⟨diagEmb κ h g, diagEmb_mem_blockUT h bl g⟩ = g := by
  apply Units.ext
  rw [blockZero_val]
  ext i j
  show diagMat r n (g : Matrix (Fin r) (Fin r) κ) (Fin.castLE h i) (Fin.castLE h j) = _
  rw [diagMat_of_lt _ (show (Fin.castLE h i).val < r from i.2) (show (Fin.castLE h j).val < r from j.2)]
  rfl
end Formalism.L2.Col
