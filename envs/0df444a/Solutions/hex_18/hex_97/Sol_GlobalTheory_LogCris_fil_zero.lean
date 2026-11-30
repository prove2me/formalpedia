-- Prove2me | solution 1 for GlobalTheory.LogCris.fil_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:48:00.821245+00:00
-- url     : https://prove2.me/submissions/4de8a2fc-d3aa-445a-ad03-6083eff1bac9

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring
namespace GlobalTheory.LogCris
theorem _root_.solution (n : ℕ) : Fil L n 0 = Set.univ := by
  ext c
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨z, rfl, fun s => by rw [Thick.pdPow_zero]; trivial⟩
end GlobalTheory.LogCris
