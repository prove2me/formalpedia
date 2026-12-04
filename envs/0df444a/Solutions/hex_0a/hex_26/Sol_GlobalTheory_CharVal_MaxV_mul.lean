-- Prove2me | solution 1 for GlobalTheory.CharVal.MaxV.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:00.108927+00:00
-- url     : https://prove2.me/submissions/2307f597-f424-4a84-ad5c-eec3eac1af8e

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Theorems.hex_44.hex_1f.Thm_GlobalTheory_CharVal_val_le_of_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
namespace GlobalTheory.CharVal
namespace _root_.GlobalTheory.CharVal.MaxV
theorem _root_.solution (h : _root_.GlobalTheory.CharVal.MaxV P I γ)
    (h' : _root_.GlobalTheory.CharVal.MaxV P J δ) : _root_.GlobalTheory.CharVal.MaxV P (I * J) (γ * δ) := by
  obtain ⟨a, ha, hγ⟩ := h.2
  obtain ⟨b, hb, hδ⟩ := h'.2
  refine ⟨fun x hx => ?_, a * b, Submodule.mul_mem_mul ha hb, by rw [map_mul, hγ, hδ]⟩
  rw [Submodule.mul_eq_span_mul_set] at hx
  refine _root_.GlobalTheory.CharVal.val_le_of_span (fun z hz => ?_) x hx
  obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_mul.1 hz
  rw [map_mul]
  exact mul_le_mul' (h.1 u hu) (h'.1 w hw)
end _root_.GlobalTheory.CharVal.MaxV
end GlobalTheory.CharVal
