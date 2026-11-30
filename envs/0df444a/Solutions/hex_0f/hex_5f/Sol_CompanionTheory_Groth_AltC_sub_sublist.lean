-- Prove2me | solution 1 for CompanionTheory.Groth.AltC.sub_sublist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:27:34.442932+00:00
-- url     : https://prove2.me/submissions/f589184a-02fb-4791-9602-0ef4209e67c4

import Mathlib
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_c6.hex_f3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_AltComb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Zc.Cos
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.AltC
namespace CompanionTheory.Groth.AltC
theorem _root_.solution {α : Type*} {h : ℕ} (W : List α) (c : Fin W.length → Fin h) (i : Fin h) :
    (sub W c i).Sublist W := by
  unfold sub
  have := (List.filter_sublist (p := fun p => decide (c p = i)) (l := List.finRange W.length)).map W.get
  rwa [← List.ofFn_eq_map, List.ofFn_get] at this
end CompanionTheory.Groth.AltC
