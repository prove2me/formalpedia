-- Prove2me | solution 1 for GlobalTheory.LatVecPair.mem_inv_coe_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:43.321825+00:00
-- url     : https://prove2.me/submissions/511b92f7-a2d1-4a9e-8709-f79b89741fbb

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatVecPair
theorem _root_.solution {𝔞 : Ideal (𝓞 E)} (h : 𝔞 ≠ ⊥) (c : E) :
    c ∈ ((𝔞 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ ↔ ∀ t ∈ 𝔞, (t : E) * c ∈ (algebraMap (𝓞 E) E).range := by
  rw [FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr h)]
  constructor
  · intro H t ht
    obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff (S := (𝓞 E)⁰)).mp
      (H _ (FractionalIdeal.mem_coeIdeal_of_mem (S := (𝓞 E)⁰) (P := E) ht))
    exact RingHom.mem_range.mpr ⟨x, by rw [hx, mul_comm]⟩
  · intro H y hy
    obtain ⟨t, ht, rfl⟩ := (FractionalIdeal.mem_coeIdeal (S := (𝓞 E)⁰)).mp hy
    obtain ⟨x, hx⟩ := RingHom.mem_range.mp (H t ht)
    exact (FractionalIdeal.mem_one_iff (S := (𝓞 E)⁰)).mpr ⟨x, by rw [hx, mul_comm]⟩
end GlobalTheory.LatVecPair
