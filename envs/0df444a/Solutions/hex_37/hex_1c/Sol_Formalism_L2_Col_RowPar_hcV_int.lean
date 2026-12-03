-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.hcV_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:23.373218+00:00
-- url     : https://prove2.me/submissions/2d5d063a-363a-44c4-9d15-ad8bf802f840

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_f2.hex_cf.Thm_Formalism_L2_Col_RowPar_bAt_int
import Theorems.hex_a2.hex_8a.Thm_Formalism_L2_Col_RowPar_eAt_int
import Theorems.hex_c8.hex_ae.Thm_Formalism_L2_Col_RowPar_vb_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution (j n : ℕ) : ∃ z : ℤ, (of P).hcV j n = z := by
  obtain ⟨s, hs⟩ := R.t_odd
  have hth : ((R.t : ℚ) - 1) / 2 = (s : ℚ) := by rw [hs]; push_cast; ring
  unfold RowPar.hcV
  split_ifs
  · exact vb_int P n
  · obtain ⟨z, hz⟩ := eAt_int P (j - 1)
    rw [hth, hz]
    generalize n - pOf R j = r
    exact ⟨-z + s - r, by push_cast; ring⟩
  · obtain ⟨z, hz⟩ := bAt_int P (j + (n - (pOf R j + R.t)))
    exact ⟨-z, by rw [hz]; push_cast; ring⟩
end Formalism.L2.Col.RowPar
