-- Prove2me | Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:03:28.678525+00:00
-- url     : https://prove2.me/theorems/ec8f0f26-89dc-5541-b61e-ef289374c613
-- title:
--   Compactly supported cohomology under isomorphism of the source
-- statement:
--   `higherShriekConstSourceIso`: higher compactly supported direct images of constant sheaves are invariant under isomorphism $X\cong Y$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_c0.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigher
import Definitions.hex_2a.hex_e8.Def_WeilConjectures_PoincareDuality_TraceFKKummerMapLevels
import Definitions.hex_07.hex_49.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevels
import Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology under isomorphism of the source -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (shriekIsoOfIso)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- Higher compactly supported direct images of constant sheaves along an isomorphic source. -/
def higherShriekConstSourceIso (ℓ : ℕ) [Fact ℓ.Prime] {X Y P S : Scheme.{0}}
    (e : X ≅ Y) (j : Y ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n : ℕ) :
    CurveTr.Dsh ℓ X ⋙ RfShriek.higher (e.hom ≫ j) p n ≅
      CurveTr.Dsh ℓ Y ⋙ RfShriek.higher j p n := by
  let A := Const X
  let B := shriek e.hom
  let C := RfShriek.higher j p n
  let D := CurveTr.Lseq ℓ
  let u : A ⋙ B ≅ Const Y :=
    Functor.isoWhiskerLeft A (shriekIsoOfIso e) ≪≫ smallEtalePullbackConstantIso e.inv
  let v : RfShriek.higher (e.hom ≫ j) p n ≅ B ⋙ C :=
    Functor.isoWhiskerRight (shriekCompIso e.hom j) (higherDirectImage p n) ≪≫
      Functor.associator _ _ _
  exact Functor.isoWhiskerLeft _ v ≪≫
    (Functor.associator (D ⋙ A) B C).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator D A B ≪≫ Functor.isoWhiskerLeft D u) C

end WeilConjectures.PoincareDuality.TraceFK


