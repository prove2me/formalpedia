-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePCEq.expPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:58:55.576053+00:00
-- url     : https://prove2.me/submissions/4f3514f4-4b15-42b0-9156-adb34ac76054

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_84.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartTop
import Definitions.hex_7d.hex_53.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqOf
import Theorems.hex_a6.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_upG_eq
import Theorems.hex_1f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_upG_subst
import Theorems.hex_30.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_upG_X
import Theorems.hex_26.hex_34.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_lin_const
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds PartialDerivEval
variable {C : Type} [Field C]
open Formalism.L2.FormalSeriesBounds.RowTiePCEq
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)]
namespace Formalism.L2.FormalSeriesBounds.RowTiePCEq
theorem _root_.solution {κ : Type} [Fintype κ] (X : RawChart C d I κ) (g : Fin 2) (i : κ) :
    X.expPt g i = upG g (X.expG g i) := by
  unfold RawChart.expG
  rw [upG_subst g (lin_const X g)]
  unfold RawChart.expPt
  congr 1
  funext j
  rw [upG_eq, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, ← upG_eq, upG_X]
end Formalism.L2.FormalSeriesBounds.RowTiePCEq
