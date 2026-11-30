-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.coordA_mem_of_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:37:44.963122+00:00
-- url     : https://prove2.me/submissions/dc1d6d0a-b91f-4475-9186-3f103cca0311

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_a9.hex_17.Thm_Formalism_ExponentWindows_TwoDown_coordA_add
import Theorems.hex_69.hex_73.Thm_Formalism_ExponentWindows_TwoDown_coordA_smul
import Theorems.hex_fe.hex_95.Thm_Formalism_ExponentWindows_TwoDown_coordA_zero
import Theorems.hex_6d.hex_d3.Thm_Formalism_ExponentWindows_TwoDown_coordA_cst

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
variable {O : Type} [CommRing O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution (b : Module.Basis (Fin r) O (Fin r → O)) (j : Fin r)
    (U : Submodule O (Fin r → O)) (a : O) (hU : ∀ u ∈ U, b.repr u j ∈ Ideal.span {a})
    (c : Fin r → PowerSeries O) (hc : c ∈ ext U) : coordA b j c ∈ Ideal.span {C a} := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [coordA_cst]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hU u hu)
    rw [← ht, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  | zero => rw [coordA_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [coordA_add]; exact add_mem hx hy
  | smul g x _ hx => rw [coordA_smul]; exact Ideal.mul_mem_left _ _ hx
end Formalism.ExponentWindows.TwoDown
