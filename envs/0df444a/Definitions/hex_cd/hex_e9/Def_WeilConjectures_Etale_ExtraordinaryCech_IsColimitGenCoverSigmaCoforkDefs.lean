-- Prove2me | Definitions.hex_cd.hex_e9.Def_WeilConjectures_Etale_ExtraordinaryCech_IsColimitGenCoverSigmaCoforkDefs
-- name    : WeilConjectures_Etale_ExtraordinaryCech_IsColimitGenCoverSigmaCoforkDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:57.230636+00:00
-- url     : https://prove2.me/theorems/cde93a7b-91a4-59eb-bb8a-b92b90e255f9
-- title:
--   Colimits of abelian sheaves on a small étale site (local instances)
-- statement:
--   - For a scheme $X$ in universe $u$, the category of abelian sheaves on the small étale site of $X$ has all colimits indexed by categories in universe $u$ (`genCoverSheafColimits`), obtained from the colimits of this Grothendieck abelian category.
--   - In particular, for a scheme $U$ and a type $I$ in universe $u$, abelian sheaves on the small étale site of $U$ have coproducts indexed by $I$ (`genCoverCoproducts`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it. Abelian sheaves take values in abelian groups of universe $u+1$, which is why colimits of size $u$ are obtained by shrinking those of size $u+1$.
-- source:
--   Auxiliary instances of this formalization (abelian sheaves on a site form a Grothendieck abelian category); no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Colimits of abelian sheaves on a small étale site (local instances) -/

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


