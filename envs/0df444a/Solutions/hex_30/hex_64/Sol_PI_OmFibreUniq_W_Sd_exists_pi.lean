-- Prove2me | solution 1 for PI.OmFibreUniq.W.Sd.exists_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:38.773497+00:00
-- url     : https://prove2.me/submissions/91ab3ded-d493-42c0-8faf-de1166ad01bb

import Mathlib
import Definitions.hex_f1.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SmulMemHermR
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_2e.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_AdditiveCharacterNontrivial
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology
open scoped TensorProduct
namespace PI.OmFibreUniq.W.Sd
theorem _root_.solution (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ π : 𝓞 F, π ∈ v.asIdeal ∧ π ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → π ∉ w.asIdeal := by
  have hv0 : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 F)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  let P : nonZeroDivisors (Ideal (𝓞 F)) := ⟨v.asIdeal, hv0⟩
  let h := orderOf (ClassGroup.mk0 P)
  have hpos : 0 < h := orderOf_pos _
  have h1 : ClassGroup.mk0 (P ^ h) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one _
  have hPh : ((P ^ h : nonZeroDivisors (Ideal (𝓞 F))) : Ideal (𝓞 F)) = v.asIdeal ^ h := by simp [P]
  have hprin : (v.asIdeal ^ h).IsPrincipal := by
    rw [← hPh]; exact (ClassGroup.mk0_eq_one_iff (P ^ h).2).1 h1
  obtain ⟨π, hπ⟩ := hprin
  refine ⟨π, ?_, ?_, ?_⟩
  · have : π ∈ v.asIdeal ^ h := by rw [hπ]; exact Ideal.mem_span_singleton_self π
    exact Ideal.pow_le_self hpos.ne' this
  · intro h0
    apply pow_ne_zero h v.ne_bot
    rw [hπ, h0]
    simp
  · intro w hw hπw
    have h2 : v.asIdeal ^ h ≤ w.asIdeal := by
      rw [hπ, Ideal.submodule_span_eq, Ideal.span_le, Set.singleton_subset_iff]; exact hπw
    have hle : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le h2
    have heq : v.asIdeal = w.asIdeal := v.isMaximal.eq_of_le w.isPrime.ne_top hle
    exact hw (HeightOneSpectrum.ext heq.symm)
end PI.OmFibreUniq.W.Sd
