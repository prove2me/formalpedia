-- Prove2me | solution 1 for Formalism.L2.Col.Wts.lamN_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:49:16.562223+00:00
-- url     : https://prove2.me/submissions/08932d9d-b28c-464e-b5f8-746deec3611e

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_ed.hex_c1.Thm_Formalism_L2_Col_lamOf_wtN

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
open Formalism.L2.Col.Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
namespace Formalism.L2.Col.Wts
theorem _root_.solution (u : Word) {j : ℕ} (hj : j ≤ R.m) (τ : X.Tau) (i : Fin (R.N j)) :
    ((W.lamN u j τ).w i : ℚ) =
      if h : i.1 < R.k then hcToWeightQ (W.hc u τ).u ⟨i.1, h⟩
      else -wG R ((W.hc u τ).e ⟨(i.1 - R.k) / (R.t + 1), R.blk_lt hj i h⟩) ((i.1 - R.k) / (R.t + 1) + 1) := by
  unfold Wts.lamN
  rw [lamOf_wtN (W.hc u τ) hj i]
  unfold Examples₂.wtN
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (R.blk_lt hj i h1) h2
end Formalism.L2.Col.Wts
