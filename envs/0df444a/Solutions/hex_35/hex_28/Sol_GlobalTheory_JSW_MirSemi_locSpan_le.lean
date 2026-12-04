-- Prove2me | solution 1 for GlobalTheory.JSW.MirSemi.locSpan_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:45:08.388825+00:00
-- url     : https://prove2.me/submissions/767f752c-3e1b-4b9c-b0aa-ba0f4a8436e3

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 E))} {F₀ : GA E a → ℂ}
namespace GlobalTheory.JSW.MirSemi
theorem _root_.solution {V : Submodule ℂ (GA E a → ℂ)} (h₁ : F₀ ∈ V)
    (h₂ : ∀ F ∈ V, ∀ h ∈ supS E a S, (fun g => F (g * h)) ∈ V)
    (h₃ : ∀ F ∈ V, ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) [SFinite ν] (k : X → ℂ)
      (γ : X → GL (Fin a) (Cinf E)), IsRapidInf ν k γ → kerInf ν k γ F ∈ V) : locSpan S F₀ ≤ V :=
  sInf_le ⟨h₁, h₂, h₃⟩
end GlobalTheory.JSW.MirSemi
