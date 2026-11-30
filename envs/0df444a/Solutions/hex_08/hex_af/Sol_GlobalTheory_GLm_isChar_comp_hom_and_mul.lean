-- Prove2me | solution 1 for GlobalTheory.GLm.isChar_comp_hom_and_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:57.690598+00:00
-- url     : https://prove2.me/submissions/d9846941-ac61-437f-8116-2dbf6e1b7083

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepCompHomAndMul
import Theorems.hex_8c.hex_42.Thm_GlobalTheory_GLm_isChar_comp_hom
import Theorems.hex_f8.hex_6d.Thm_GlobalTheory_GLm_isChar_mul_fun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm
namespace GlobalTheory.GLm
theorem _root_.solution :
    (∀ (G M : Type) [Group G] [Group M] (π : G →* M) (χ : M → ℂ),
      IsChar χ → IsChar (fun x => χ (π x))) ∧
    ∀ (G : Type) [Group G] (α β : G → ℂ), IsChar α → IsChar β → IsChar (fun x => α x * β x) :=
  ⟨fun _ _ _ _ π χ h => isChar_comp_hom π χ h, fun _ _ α β hα hβ => isChar_mul_fun α β hα hβ⟩
end GlobalTheory.GLm
