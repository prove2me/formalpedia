-- Prove2me | Definitions.hex_ef.hex_41.Def_WeilConjectures_Etale_ExtraordinaryCech_IsColimitGenCoverSigmaCoforkDefs3
-- name    : WeilConjectures_Etale_ExtraordinaryCech_IsColimitGenCoverSigmaCoforkDefs3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:45:51.69849+00:00
-- url     : https://prove2.me/theorems/ef418b0e-2077-567c-88d3-ab9832b72cd6
-- title:
--   Small colimits and coproducts of étale abelian sheaves (local instances)
-- statement:
--   - For a scheme $X$ (universe $u$), the category of abelian sheaves on the small étale site of $X$ has all colimits indexed by categories in universe $u$ (`genCoverSheafColimits`): it is a Grothendieck abelian category, hence has colimits of size $u+1$, which shrink to size $u$.
--   - In particular, for a family $I$ in universe $u$, it has coproducts indexed by $I$ (`genCoverCoproducts`). They are used for the Čech cofork of an arbitrary étale generator cover (`isColimit_genCoverSigmaCofork`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Small colimits and coproducts of étale abelian sheaves (local instances) -/

set_option autoImplicit false
noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.ExtraordinaryCech

section GeneratorCover

variable {U : Scheme.{u}} {V : U.Etale} {I : Type u}
  {W : I → U.Etale} (a : ∀ i, W i ⟶ V)
  (ha : Sieve.ofArrows W a ∈ Scheme.smallEtaleTopology U V)
  [coverPullbacks : HasPullbacks U.Etale] (N : ℕ)

set_option quotPrecheck false

local instance genCoverSheafColimits {X : Scheme.{u}} :
    HasColimitsOfSize.{u, u} (SmallEtaleAbelianSheaf X) :=
  letI : HasColimitsOfSize.{u + 1, u + 1} (SmallEtaleAbelianSheaf X) :=
    IsGrothendieckAbelian.hasColimits.{u + 1} (SmallEtaleAbelianSheaf X)
  hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} (SmallEtaleAbelianSheaf X)

local instance genCoverCoproducts : HasColimitsOfShape (Discrete I) (SmallEtaleAbelianSheaf U) :=
  @HasColimitsOfSize.has_colimits_of_shape _ _ (genCoverSheafColimits (X := U)) (Discrete I) _

end GeneratorCover

end WeilConjectures.Etale.ExtraordinaryCech


