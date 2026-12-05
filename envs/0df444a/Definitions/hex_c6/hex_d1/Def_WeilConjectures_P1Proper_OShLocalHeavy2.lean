-- Prove2me | Definitions.hex_c6.hex_d1.Def_WeilConjectures_P1Proper_OShLocalHeavy2
-- name    : WeilConjectures_P1Proper_OShLocalHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:28.710843+00:00
-- url     : https://prove2.me/theorems/c6d1ac32-00a2-56f1-a3e6-ace208f6a33d
-- title:
--   The extension property is invariant under isomorphism
-- statement:
--   For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. The file proves that `ESurj0A48` transfers along isomorphisms in `CommRingCat`.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.OShLocal.esurj0A48_of_ringEquiv` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e5.hex_3f.Thm_WeilConjectures_P1Proper_OShLocal_esurj0A48_of_ringEquiv
import Definitions.hex_d1.hex_f9.Def_WeilConjectures_P1Proper_OShLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The extension property is invariant under isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.P1Proper.OShLocal

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Etale

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [AlgebraicGeometry.Etale g] {Ω : Type u} [Field Ω]
  [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

end Etale

section Open

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
  (U : S.Opens) (hs : Set.range s.base ⊆ U)

variable {U} (hU : IsAffineOpen U)

end Open

section Transport

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

theorem esurj0A48_of_iso {R T : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing T] (e : R ≅ T)
    (h : ESurj0A48 R) : ESurj0A48 T :=
  WeilConjectures.P1Proper.OShLocal.esurj0A48_of_ringEquiv e.commRingCatIsoToRingEquiv h

end Transport

end WeilConjectures.P1Proper.OShLocal


