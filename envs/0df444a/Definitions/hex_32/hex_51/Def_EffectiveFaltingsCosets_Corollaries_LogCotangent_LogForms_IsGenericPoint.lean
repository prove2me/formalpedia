-- Prove2me | Definitions.hex_32.hex_51.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_IsGenericPoint
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_IsGenericPoint
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:40.209103+00:00
-- url     : https://prove2.me/theorems/325144a5-40ba-5c7e-a313-1877c7dd3b95
-- title:
--   Generic point of a chart
-- statement:
--   A predicate that a point $\xi$ lies in a chart, generates its field, and every homogeneous relation satisfied by $\xi$ is satisfied by every point.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:202

import Mathlib
import Definitions.hex_a3.hex_fa.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_InChart
import Definitions.hex_1f.hex_06.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial
namespace LogForms
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)
  {K : Type} [Field K] [Algebra k K]

def IsGenericPoint (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.InChart o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.Point L) (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0


