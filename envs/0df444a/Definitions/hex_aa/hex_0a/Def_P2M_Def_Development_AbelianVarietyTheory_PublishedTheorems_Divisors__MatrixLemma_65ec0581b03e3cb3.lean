-- Prove2me | Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:45:57.682361+00:00
-- url     : https://prove2.me/theorems/aa0ae40c-4b71-4668-a6b0-f4e5072868f9
-- title:
--   Matrix Lemma
-- statement:
--   Definitions and structural lemmas for Matrix Lemma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/MatrixLemma.lean

import Mathlib
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
namespace GlobalTheory.Published
def MatrixLemma : Prop := ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K) (h : HermFam K (Fin F.P₀.g → K))
  (ρ : (K →+* ℂ) → ℝ), F.IsHerm h → F.IsRho ρ →
    (∑ σ, (ρ σ ^ 2)⁻¹) / (Module.finrank ℚ K : ℝ) ≤
      14 * max 1 (max (F.falt h - (F.P₀.g : ℝ) / 2 * Real.log Real.pi) (Real.log (F.P₀.g.factorial : ℝ)))
end GlobalTheory.Published


