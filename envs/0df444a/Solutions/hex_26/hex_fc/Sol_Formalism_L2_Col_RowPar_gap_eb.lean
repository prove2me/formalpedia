-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.gap_eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:33:15.905792+00:00
-- url     : https://prove2.me/submissions/25eb2511-383b-40fa-8043-fde53d106e31

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_95.hex_fa.Thm_Formalism_L2_Col_RowPar_bAt_of
import Theorems.hex_11.hex_6f.Thm_Formalism_L2_Col_RowPar_eAt_of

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
theorem _root_.solution {c : ℕ} (h : c + 1 < R.m) : ((R.t : ℚ) + 3) / 2 ≤ (of P).bAt (c + 1) - (of P).eAt c := by
  rw [bAt_of P h, eAt_of P (by omega : c < R.m)]
  exact P.gap_eb ⟨c, by omega⟩ h
end Formalism.L2.Col.RowPar
