-- Prove2me | Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:51:03.925492+00:00
-- url     : https://prove2.me/theorems/0a0859b0-74be-4155-8695-c70cf3977349
-- title:
--   Exponential Polynomial Char Span
-- statement:
--   Definitions and structural lemmas for Exponential Polynomial Char Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.TranslateSpan
open Classical in

noncomputable def weight (p : ℂ[X]) : ℕ := if p = 0 then 0 else p.natDegree + 1
noncomputable def diff (a b r : ℂ) (p : ℂ[X]) : ℂ[X] := C a * taylor r p - C b * p
section
variable {G : Type} [CommGroup G] (L : G → ℝ) {ι : Type} [Fintype ι] (χ : ι → G →* ℂˣ)
noncomputable def spanTr (P : ι → ℂ[X]) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun s : G => fun t : G =>
    ∑ i, (P i).eval ((L (s * t) : ℝ) : ℂ) * ((χ i (s * t) : ℂˣ) : ℂ))
end
end GlobalTheory.TranslateSpan
namespace GlobalTheory
end GlobalTheory


