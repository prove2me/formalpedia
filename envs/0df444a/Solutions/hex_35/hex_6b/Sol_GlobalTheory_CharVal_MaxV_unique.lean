-- Prove2me | solution 1 for GlobalTheory.CharVal.MaxV.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:00:28.682143+00:00
-- url     : https://prove2.me/submissions/20c83ef9-71f6-4397-96db-c9208aa3eff2

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton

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
    (h' : _root_.GlobalTheory.CharVal.MaxV P I δ) : γ = δ := by
  obtain ⟨a, ha, hγ⟩ := h.2
  obtain ⟨b, hb, hδ⟩ := h'.2
  exact le_antisymm (hγ ▸ h'.1 a ha) (hδ ▸ h.1 b hb)
end _root_.GlobalTheory.CharVal.MaxV
end GlobalTheory.CharVal
