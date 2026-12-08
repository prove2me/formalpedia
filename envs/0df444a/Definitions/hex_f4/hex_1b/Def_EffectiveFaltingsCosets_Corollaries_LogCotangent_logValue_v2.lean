-- Prove2me | Definitions.hex_f4.hex_1b.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_logValue_v2
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_logValue_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:11.34517+00:00
-- url     : https://prove2.me/theorems/f41b20f0-3e98-5841-aed4-8b1a3b2399a9
-- title:
--   Value of a logarithmic form
-- statement:
--   Computes a normalised combination of the coefficients, a point $x$ and a tangent vector $y$, rescaling coordinates in the boundary set by $x_b/x_l$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:113

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def logValue (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)


