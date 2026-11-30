-- Prove2me | Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:47:50.866+00:00
-- url     : https://prove2.me/theorems/e222af52-2063-5282-8b80-856cfa74cb0a
-- title:
--   Zeta Pair
-- statement:
--   Definitions and structural lemmas for Zeta Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ZetaPair.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
namespace GlobalTheory.HenQ
def eulerL (K : Type) [Field K] [NumberField K] (B : HeightOneSpectrum (𝓞 K) → Multiset ℂ)
    (S : Set (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  ∏' w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
    ((B w.1).map fun b => (1 - b * ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹).prod
def eulerLd (K : Type) [Field K] [NumberField K] (B : HeightOneSpectrum (𝓞 K) → Multiset ℂ)
    (S : Set (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  eulerL K (fun w => (B w).map (·⁻¹)) S (1 - s)
def capPoly (m : Multiset ℂ) : ℂ[X] := (m.map fun z => (X + C z) * (X + C z + 1)).prod
def ZetaPair (L L' : ℂ → ℂ) (β : ℂ[X]) : Prop :=
  ∃ (Z W A B : ℂ → ℂ) (k : ℂ) (c : ℝ), Differentiable ℂ Z ∧ Differentiable ℂ W ∧ Z ≠ 0 ∧ W ≠ 0 ∧ k ≠ 0 ∧
    (∀ s : ℂ, c < s.re → Z s = L s * A s ∧ W s = L (s + 2) * β.eval s * A s) ∧
    (∀ s : ℂ, s.re < -c → Z s = L' s * B s ∧ W s = k * L' (s + 2) * B s)
end GlobalTheory.HenQ


