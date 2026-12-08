-- Prove2me | Definitions.hex_4e.hex_af.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_logValue
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_logValue
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:05.554083+00:00
-- url     : https://prove2.me/theorems/4eaf6e4e-f197-56d8-8a2d-00580903387b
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


