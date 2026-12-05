-- Prove2me | Definitions.hex_ab.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigherHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineHigherHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:51:26.482266+00:00
-- url     : https://prove2.me/theorems/ab083f47-4382-5897-b11d-046e1fcfc1dd
-- title:
--   Compactly supported R² of the affine line
-- statement:
--   $R^2\pi_!$ of constant sheaves on $\mathbb A^1_A$ is $R^2\pi_*$ of constant sheaves on $\mathbb P^1_A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_72.hex_41.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcisionHeavy2
import Definitions.hex_45.hex_c0.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigher

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.affineLineHigherInfinityClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported R² of the affine line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι)

namespace WeilConjectures.PoincareDuality.TraceFK

variable (A : Type) [CommRing A]

set_option backward.isDefEq.respectTransparency.types false in
/-- Excision of the section at infinity for constant sheaves, in degree 2. -/
private def affineLineExcisionConst :
    ((Const (P1 A) ⋙ restr (jCompl (infι A))) ⋙ shriek (jCompl (infι A))) ⋙
        higherDirectImage (P1.π A) 2 ≅ Const (P1 A) ⋙ higherDirectImage (P1.π A) 2 :=
  haveI : ∀ M, IsIso ((Functor.whiskerRight (Functor.whiskerLeft (Const (P1 A))
      (shriekAdj (jCompl (infι A))).counit) (higherDirectImage (P1.π A) 2)).app M) :=
    fun M ↦ isIso_affineLine_excision A ((Const (P1 A)).obj M)
  @asIso _ _ _ _ (Functor.whiskerRight (Functor.whiskerLeft (Const (P1 A))
    (shriekAdj (jCompl (infι A))).counit) (higherDirectImage (P1.π A) 2))
    (NatIso.isIso_of_isIso_app _)

/-- `R²π_!` of constant sheaves on `𝔸¹_A` is `R²π_*` of constant sheaves on `ℙ¹_A`. -/
def affineLineHigherExcision :
    Const (Spec (.of (Polynomial A))) ⋙ RfShriek.higher (P1.ιU A) (P1.π A) 2 ≅
      Const (P1 A) ⋙ higherDirectImage (P1.π A) 2 :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (affineLine_coefficients A) _ ≪≫ affineLineExcisionConst A

end WeilConjectures.PoincareDuality.TraceFK


