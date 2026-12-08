-- Prove2me | Definitions.hex_71.hex_dc.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw_SizedSubgroup
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw_SizedSubgroup
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:28.310803+00:00
-- url     : https://prove2.me/theorems/71dc2c8d-b177-57fb-96b3-1d4221e7cce6
-- title:
--   Subgroup of bounded size
-- statement:
--   A predicate saying a subgroup of the points is described by bounded-size data, via a point $\delta$ and coordinates satisfying size conditions over a larger field.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:235

import Mathlib
import Definitions.hex_e5.hex_7f.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_AlgOfSize
import Definitions.hex_53.hex_7c.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_Specialises
import Definitions.hex_b2.hex_1d.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_instAddCommGroupPoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def LogForms.GroupLaw.SizedSubgroup {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.Point E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.Point L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.Has b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g (fun t : T => b t) (b l)) ∧
    ∀ p : G.Point E, p ∈ H ↔ δ.Specialises E p


