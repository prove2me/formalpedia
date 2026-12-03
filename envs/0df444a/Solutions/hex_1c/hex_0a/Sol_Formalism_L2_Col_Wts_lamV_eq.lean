-- Prove2me | solution 1 for Formalism.L2.Col.Wts.lamV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:55:07.846458+00:00
-- url     : https://prove2.me/submissions/3b96ea39-e7c4-44b0-80dc-6c2dd0465baf

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_fd.hex_aa.Thm_Formalism_L2_Col_RowPar_lamV_eq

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
variable {W}
namespace Formalism.L2.Col.Wts
theorem _root_.solution (hW : W.Ok) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) (τ : X.Tau) (i : Fin R.nV) :
    ((W.lamV j τ).w i : ℚ) = (W.row τ).lamVQ j i := by
  obtain ⟨P, hP⟩ := hW.row_ok τ
  unfold Wts.lamV
  rw [← hP]
  exact RowPar.lamV_eq P h1 h2 i
end Formalism.L2.Col.Wts
