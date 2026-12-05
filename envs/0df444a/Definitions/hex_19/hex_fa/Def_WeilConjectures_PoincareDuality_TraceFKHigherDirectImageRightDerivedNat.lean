-- Prove2me | Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:13:20.720661+00:00
-- url     : https://prove2.me/theorems/19fa0666-f5c0-5203-9dab-ab1f624ded36
-- title:
--   Higher direct images are right derived functors
-- statement:
--   `higherDirectImageRightDerivedNatIso f n`: $R^nf_*\cong R^n(f_*)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_b0.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageSheafifyNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images are right derived functors -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private lemma higherDirectImage_rightDerived_naturality {X Y : Scheme.{0}} (f : X ⟶ Y)
    {G G' : SmallEtaleAbelianSheaf X} (α : G ⟶ G') (n : ℕ) :
    (higherDirectImage f (n + 1)).map α ≫ (higherDirectImageIsoRightDerived f G' (n + 1)).hom =
      (higherDirectImageIsoRightDerived f G (n + 1)).hom ≫
        ((smallEtalePushforward f).rightDerived (n + 1)).map α := by
  let R := injectiveResolution G
  let R' := injectiveResolution G'
  let F := smallEtalePushforward f
  let φ : InjectiveResolution.Hom R R' α :=
    ⟨InjectiveResolution.desc α R' R, by
      rw [InjectiveResolution.desc_commutes_zero]
      simp⟩
  let a := higherDirectImageIsoHomology f R n
  let a' := higherDirectImageIsoHomology f R' n
  let b := R.isoRightDerivedObj F (n + 1)
  let b' := R'.isoRightDerivedObj F (n + 1)
  let m := (higherDirectImage f (n + 1)).map α
  let r := (F.rightDerived (n + 1)).map α
  let h := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) (n + 1)
  have ha : m ≫ a'.hom = a.hom ≫ h :=
    higherDirectImageIsoHomology_naturality f φ n
  have hb : b.inv ≫ r = h ≫ b'.inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality α R R' φ.hom
      (InjectiveResolution.desc_commutes_zero α R' R) F (n + 1)
  change m ≫ (a'.hom ≫ b'.inv) = (a.hom ≫ b.inv) ≫ r
  calc
    _ = (m ≫ a'.hom) ≫ b'.inv := (Category.assoc _ _ _).symm
    _ = (a.hom ≫ h) ≫ b'.inv := congrArg (fun k ↦ k ≫ b'.inv) ha
    _ = a.hom ≫ (h ≫ b'.inv) := Category.assoc _ _ _
    _ = a.hom ≫ (b.inv ≫ r) := congrArg (fun k ↦ a.hom ≫ k) hb.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- `Rⁿf_*` is the `n`-th right derived functor of `f_*`. -/
def higherDirectImageRightDerivedNatIso {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) :
    higherDirectImage f n ≅ (smallEtalePushforward f).rightDerived n :=
  match n with
  | 0 => higherDirectImageZeroIso f ≪≫ (smallEtalePushforward f).rightDerivedZeroIsoSelf.symm
  | q + 1 => NatIso.ofComponents (fun G ↦ higherDirectImageIsoRightDerived f G (q + 1))
      (fun α ↦ higherDirectImage_rightDerived_naturality f α q)

end WeilConjectures.PoincareDuality.TraceFK


