-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.marg_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:42:03.97097+00:00
-- url     : https://prove2.me/submissions/cafad338-edd0-486c-b4d9-d3e80f7d8db8

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_92.hex_ec.Thm_Formalism_MainNotions_AuxBlock8_Pf_marg_fibre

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
open Classical
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (φ : β → α) (hφ : Function.Injective φ) (T : α → Finset ℤ) (T' : β → Finset ℤ)
    (hT : ∀ i, T' i = T (φ i)) (F : (β → ℤ) → ℝ) :
    ∑ a ∈ Fintype.piFinset T, F (fun i => a (φ i)) = (margC φ T : ℝ) * ∑ a' ∈ Fintype.piFinset T', F a' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Fintype.piFinset T) (t := Fintype.piFinset T')
    (g := fun a i => a (φ i)) (f := fun a => F (fun i => a (φ i))) (fun a ha => by
      rw [Fintype.mem_piFinset] at ha ⊢
      intro i
      rw [hT]
      exact ha (φ i))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' ha' => ?_
  rw [Fintype.mem_piFinset] at ha'
  have e : ∑ a ∈ (Fintype.piFinset T).filter (fun a => (fun i => a (φ i)) = a'), F (fun i => a (φ i)) =
      ∑ a ∈ (Fintype.piFinset T).filter (fun a => (fun i => a (φ i)) = a'), F a' :=
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  rw [e, Finset.sum_const, marg_fibre φ hφ T a' (fun i => by rw [← hT]; exact ha' i), nsmul_eq_mul]
end Formalism.MainNotions.AuxBlock8.Pf
