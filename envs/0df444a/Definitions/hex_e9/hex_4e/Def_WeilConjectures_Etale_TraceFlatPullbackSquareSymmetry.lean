-- Prove2me | Definitions.hex_e9.hex_4e.Def_WeilConjectures_Etale_TraceFlatPullbackSquareSymmetry
-- name    : WeilConjectures_Etale_TraceFlatPullbackSquareSymmetry
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:33:56.129449+00:00
-- url     : https://prove2.me/theorems/e94eec1a-42be-5b35-a50c-eb4a8573ee7c
-- title:
--   Symmetry of the pullback-square isomorphism
-- statement:
--   The isomorphism of pullback functors attached to a commutative square, for the flipped square, is the inverse of the original (`sqPullIso_flip_inv_nat`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Symmetry of the pullback-square isomorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Additivity (pullbackCongr sqPullIso)

namespace WeilConjectures.Etale.TraceFlat

private theorem pullbackCongr_symm {A B : Scheme.{0}} {a b : A ⟶ B} (e : a = b) :
    pullbackCongr e.symm = (pullbackCongr e).symm := by
  cases e
  rfl

private theorem reversedIso_inv {D : Type*} [Category* D] {A A₀ B₀ B : D}
    (a : A₀ ≅ A) (b : A₀ ≅ B₀) (c : B₀ ≅ B) :
    (c.symm ≪≫ b.symm ≪≫ a).inv = (a.symm ≪≫ b ≪≫ c).hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

theorem sqPullIso_flip_inv_nat {A B A' B' : Scheme.{0}}
    (a : A ⟶ B) (b : B' ⟶ B) (c : A' ⟶ A) (d : A' ⟶ B')
    (e : c ≫ a = d ≫ b) :
    (sqPullIso b a c d e).inv = (sqPullIso a b d c e.symm).hom := by
  unfold sqPullIso
  rw [pullbackCongr_symm e]
  exact reversedIso_inv (smallEtalePullbackComp c a) (pullbackCongr e) (smallEtalePullbackComp d b)

end WeilConjectures.Etale.TraceFlat


