-- Prove2me | Definitions.hex_a3.hex_fc.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:14.789511+00:00
-- url     : https://prove2.me/theorems/a3fce999-8b93-5efa-aa10-d9509ec0ac86
-- title:
--   Group law on log forms points
-- statement:
--   A structure giving each point set an additive commutative group structure, together with polynomial addition formulas that are complete and sound.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:162

import Mathlib
import Definitions.hex_a3.hex_fa.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_InChart
import Definitions.hex_c3.hex_df.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_Has
import Definitions.hex_ea.hex_c8.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_value

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.AmpleCotangent
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}
namespace LogForms
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)

structure GroupLaw where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.Point L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).Has fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y z o o' o'', P.Has x → Q.Has y →
    ((group L).sub P Q).Has z → ω.InChart o x → ω.InChart o' y → ω.InChart o'' z →
      ∀ a (D : Derivation k L L), ω.value a o'' z D = ω.value a o x D - ω.value a o' y D


