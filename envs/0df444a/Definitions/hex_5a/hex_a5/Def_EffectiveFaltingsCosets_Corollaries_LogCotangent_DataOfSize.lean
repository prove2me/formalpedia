-- Prove2me | Definitions.hex_5a.hex_a5.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_DataOfSize
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_DataOfSize
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:28.017455+00:00
-- url     : https://prove2.me/theorems/5aa55e4a-52cd-54c4-ae82-68e60e0d1047
-- title:
--   Data of a given size
-- statement:
--   A predicate collecting size conditions: $\theta$ generates the field, has a bounded annihilating polynomial, the number of equations and dimensions are at most $g$, and all coefficients are sized.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:184

import Mathlib
import Definitions.hex_d3.hex_80.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms
import Definitions.hex_fa.hex_2d.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_Sized

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.AmpleCotangent
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def DataOfSize (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : LogForms ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, Sized g θ (ρ i)) ∧ ∀ a b l, Sized g θ (ω.c a b l)


