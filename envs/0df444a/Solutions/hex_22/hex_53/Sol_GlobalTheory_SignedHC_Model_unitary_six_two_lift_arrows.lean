-- Prove2me | solution 1 for GlobalTheory.SignedHC.Model.unitary_six_two_lift_arrows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:19:39.651242+00:00
-- url     : https://prove2.me/submissions/bf471919-70e9-4bf7-81ec-56664dbc87fe

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.Model
namespace GlobalTheory.SignedHC.Model
theorem _root_.solution :
    (∀ i ∈ range 4, ∀ j ∈ range 5, grid4.parD (i + 1) j = liftMinus (grid4.cen (4 - i)) 3 (grid4.parD i j) ∧
      FarFrom (grid4.cen (4 - i)) 2 (grid4.parD i j)) ∧
    (∀ i ∈ range 5, ∀ j ∈ range 4, grid4.parD i (j + 1) = liftPlus (-grid4.e (j + 1)) 3 (grid4.parD i j) ∧
      FarFrom (-grid4.e (j + 1)) 3 (grid4.parD i j)) ∧
    (∀ i ∈ range 4, grid4.parPi (i + 1) = liftMinus (grid4.cen (4 - i)) 2 (grid4.parPi i) ∧
      grid4.parPi (i + 1) ≠ liftPlus (grid4.cen (4 - i)) 2 (grid4.parPi i)) ∧
    (∀ j ∈ range 4, grid4.parX (j + 1) = liftPlus (-grid4.e (j + 1)) 4 (grid4.parX j)) := by decide +kernel
end GlobalTheory.SignedHC.Model
