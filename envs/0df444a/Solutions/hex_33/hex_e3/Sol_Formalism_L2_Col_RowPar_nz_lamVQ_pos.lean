-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.nz_lamVQ_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:57.710279+00:00
-- url     : https://prove2.me/submissions/c97ba55d-6b65-4813-90e8-e855cdc0c45f

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Theorems.hex_8d.hex_1a.Thm_Formalism_L2_Col_nz_posV_val
import Theorems.hex_82.hex_ef.Thm_Formalism_L2_Col_nz_pV_eq
import Theorems.hex_36.hex_10.Thm_Formalism_L2_Col_RowPar_cast_pOf
import Theorems.hex_3f.hex_9a.Thm_Formalism_L2_Col_RowPar_cast_qOf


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
variable (R : Ranks) (j : ℕ)
variable {R j}
namespace Formalism.L2.Col
namespace RowPar
theorem _root_.solution (S : RowPar R) (h1 : 1 ≤ j) (h2 : j ≤ R.m) (a : Fin R.nV) (h : R.r ≤ a.1) :
    S.lamVQ j (posV R j a) = -S.eAt (j - 1) + sV R j := by
  have hp := nz_pV_eq h2
  have hle := nz_pV_le R j
  have ha := a.2
  unfold Ranks.nV at ha
  have e : (posV R j a).1 = a.1 - R.r + RowPar.pOf R j := by
    rw [nz_posV_val]
    unfold posVn
    rw [if_neg (by omega), if_neg (by omega), hp]
  unfold RowPar.lamVQ
  rw [e, if_neg (by omega), if_pos (by omega)]
  unfold RowPar.dV sV
  rw [RowPar.cast_pOf h1, RowPar.cast_qOf h2]
  ring
end RowPar
end Formalism.L2.Col
