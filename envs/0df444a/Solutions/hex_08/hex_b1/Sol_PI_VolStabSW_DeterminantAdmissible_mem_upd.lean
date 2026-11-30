-- Prove2me | solution 1 for PI.VolStabSW.DeterminantAdmissible.mem_upd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:16:30.190275+00:00
-- url     : https://prove2.me/submissions/c9d51a4d-5a13-47a1-a3a5-f3f6b0f25e05

import Mathlib
import Definitions.hex_85.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmA
import Definitions.hex_01.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmB
import Theorems.hex_e8.hex_f8.Thm_PI_VolStabSW_DeterminantAdmissible_upd_self
import Theorems.hex_da.hex_4e.Thm_PI_VolStabSW_DeterminantAdmissible_upd_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
open Classical
namespace PI.VolStabSW.DeterminantAdmissible
theorem _root_.solution (D : ι → ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)) (c : ι)
    (v : HeightOneSpectrum (𝓞 F)) (C : Set (Fv F v)) (y : ι → Af F) :
    y ∈ boxS (upd D c v C) ↔ y ∈ boxS D ∧ y c v ∈ C := by
  classical
  constructor
  · intro hy
    refine ⟨fun c' w => ?_, ?_⟩
    · have h := hy c' w
      by_cases hc : c' = c
      · subst hc
        rw [upd_self] at h
        by_cases hw : w = v
        · subst hw
          rw [Function.update_self] at h
          exact h.1
        · rw [Function.update_of_ne hw] at h
          exact h
      · rw [upd_ne D c v C hc] at h
        exact h
    · have h := hy c v
      rw [upd_self, Function.update_self] at h
      exact h.2
  · rintro ⟨hy, hC⟩ c' w
    by_cases hc : c' = c
    · subst hc
      rw [upd_self]
      by_cases hw : w = v
      · subst hw
        rw [Function.update_self]
        exact ⟨hy _ _, hC⟩
      · rw [Function.update_of_ne hw]
        exact hy _ _
    · rw [upd_ne D c v C hc]
      exact hy _ _
end PI.VolStabSW.DeterminantAdmissible
