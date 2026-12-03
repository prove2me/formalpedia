-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.eAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:43.034425+00:00
-- url     : https://prove2.me/submissions/b986794a-7125-4220-a01f-954f9f21d3e4

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas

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
theorem _root_.solution {n : ℕ} (h : n < R.m) : (of P).eAt n = P.e ⟨n, h⟩ := by
  unfold RowPar.eAt
  rw [dif_pos h]
  rfl
end Formalism.L2.Col.RowPar
