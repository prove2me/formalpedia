-- Prove2me | Definitions.hex_26.hex_d8.Def_Common_Corollaries_LogCotangent_Homogeneous
-- name    : Common_Corollaries_LogCotangent_Homogeneous
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:02.724664+00:00
-- url     : https://prove2.me/theorems/26d82d9c-098c-5dcc-81ed-6b2a3d275709
-- title:
--   Homogeneous family of polynomials
-- statement:
--   A predicate on a family of multivariate polynomials saying each member is homogeneous of some degree.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:107 (identical copy shared by EffectiveFaltings.lean, EffectiveFaltingsCosets.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e


