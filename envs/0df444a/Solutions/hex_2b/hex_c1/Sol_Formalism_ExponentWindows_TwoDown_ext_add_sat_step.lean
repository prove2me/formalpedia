-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.ext_add_sat_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:01:16.899083+00:00
-- url     : https://prove2.me/submissions/a9135053-5cb6-44c2-a2de-693a4a0fdb32

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_a9.hex_17.Thm_Formalism_ExponentWindows_TwoDown_coordA_add
import Theorems.hex_69.hex_73.Thm_Formalism_ExponentWindows_TwoDown_coordA_smul
import Theorems.hex_c7.hex_b0.Thm_Formalism_ExponentWindows_TwoDown_sum_coordA
import Theorems.hex_23.hex_32.Thm_Formalism_ExponentWindows_TwoDown_coordA_mem_of_ext
import Theorems.hex_bc.hex_49.Thm_Formalism_ExponentWindows_TwoDown_cst_mem_ext
import Theorems.hex_a9.hex_b7.Thm_Formalism_ExponentWindows_TwoDown_exists_adapted_basis
import Theorems.hex_9e.hex_90.Thm_Formalism_ExponentWindows_TwoDown_adapted_of_saturated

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
    (hP : ∀ z, C ϖ * z ∈ Ideal.span {P} → z ∈ Ideal.span {P}) (w : Fin r → PowerSeries O)
    (h : ∃ c z, c ∈ ext V ∧ C ϖ • w = c + P • z) :
    ∃ c z, c ∈ ext V ∧ w = c + P • z := by
  obtain ⟨c, z, hc, hw⟩ := h
  obtain ⟨b, hb⟩ := exists_adapted_basis V
  have hj : ∀ j, ∃ c' t' : PowerSeries O, coordA b j w = c' + P * t' ∧
      c' • cst (b j) ∈ ext V := by
    intro j
    obtain ⟨a, ha, hab⟩ := hb j
    rcases adapted_of_saturated ϖ hϖ V hV b j a ha hab with hbj | h0
    · exact ⟨coordA b j w, 0, by simp, Submodule.smul_mem _ _ (cst_mem_ext V _ hbj)⟩
    · have hc0 : coordA b j c = 0 := by
        have := coordA_mem_of_ext b j V 0 (fun u hu => by rw [h0 u hu]; exact zero_mem _) c hc
        rw [map_zero, Ideal.mem_span_singleton, zero_dvd_iff] at this
        exact this
      have e1 := congrArg (coordA b j) hw
      rw [coordA_smul, coordA_add, coordA_smul, hc0, zero_add] at e1
      have : coordA b j w ∈ Ideal.span {P} :=
        hP _ (by rw [e1]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp this
      exact ⟨0, t, by rw [← ht]; ring, by rw [zero_smul]; exact zero_mem _⟩
  choose c' t' hct hmem using hj
  refine ⟨∑ j, c' j • cst (b j), ∑ j, t' j • cst (b j), Submodule.sum_mem _ (fun j _ => hmem j), ?_⟩
  conv_lhs => rw [← sum_coordA b w]
  simp_rw [hct, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
end Formalism.ExponentWindows.TwoDown
