-- Prove2me | Definitions.hex_53.hex_7c.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_Specialises
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_Specialises
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:30.526569+00:00
-- url     : https://prove2.me/theorems/537c9993-06ea-547f-8758-2d17776764c3
-- title:
--   Specialisation of a point
-- statement:
--   A predicate that a point $p$ is a specialisation of $P$ over a field $E$: every homogeneous polynomial vanishing at $P$ also vanishes at $p$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:222

import Mathlib
import Definitions.hex_1f.hex_06.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']
namespace LogForms

def Point.Specialises (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.Point K) (p : ω.Point L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0


