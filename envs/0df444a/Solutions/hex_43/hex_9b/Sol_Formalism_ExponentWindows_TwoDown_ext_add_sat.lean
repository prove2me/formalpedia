-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.ext_add_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:26:56.152567+00:00
-- url     : https://prove2.me/submissions/eff7e299-df55-482f-b7dd-f875912d7688

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_2b.hex_c1.Thm_Formalism_ExponentWindows_TwoDown_ext_add_sat_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    (V : Submodule O (Fin r → O)) (hV : Saturated ϖ V) (P : PowerSeries O)
    (hP : ∀ z, C ϖ * z ∈ Ideal.span {P} → z ∈ Ideal.span {P}) (N : ℕ)
    (w : Fin r → PowerSeries O) (h : ∃ c z, c ∈ ext V ∧ C (ϖ ^ N) • w = c + P • z) :
    ∃ c z, c ∈ ext V ∧ w = c + P • z := by
  induction N generalizing w with
  | zero => simpa using h
  | succ N ih =>
    apply ih
    apply ext_add_sat_step ϖ hϖ V hV P hP
    obtain ⟨c, z, hc, hw⟩ := h
    refine ⟨c, z, hc, ?_⟩
    rw [← hw, smul_smul, ← map_mul, ← pow_succ']
end Formalism.ExponentWindows.TwoDown
