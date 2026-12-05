-- Prove2me | Definitions.hex_36.hex_5c.Def_WeilConjectures_PoincareDuality_FundSuccLerayNatHeavy2
-- name    : WeilConjectures_PoincareDuality_FundSuccLerayNatHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:27:04.614268+00:00
-- url     : https://prove2.me/theorems/365c6463-1532-5e6e-9737-43b762c05f54
-- title:
--   Higher direct images before a finite pushforward
-- statement:
--   For finite $g$: $R^q(g\circ f)_*\cong g_*R^qf_*$ (`compLerayNat`), and finite base change (`finiteBCNat`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e2.hex_89.Thm_WeilConjectures_PoincareDuality_FundSucc_LerayNat_compIso_naturality
import Definitions.hex_ab.hex_b3.Def_WeilConjectures_PoincareDuality_FundSuccLerayNatHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images before a finite pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.FundSucc.LerayNat

universe u

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)



end Site

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)



end Site

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)



end Site

open WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness in

/-- `R^q (f ≫ g)_* ≅ g_* ∘ R^q f_*` for finite `g`. -/
def compLerayNat {Y X W : Scheme.{0}} (f : Y ⟶ X) (g : X ⟶ W) [IsFinite g] :
    ∀ q, higherDirectImage (f ≫ g) q ≅ higherDirectImage f q ⋙ smallEtalePushforward g
  | 0 => higherDirectImageZeroIso (f ≫ g) ≪≫ (smallEtalePushforwardComp f g).symm ≪≫
      Functor.isoWhiskerRight (higherDirectImageZeroIso f).symm (smallEtalePushforward g)
  | n + 1 => NatIso.ofComponents (fun N ↦ higherDirectImageCompIso f g N (n + 1))
      (fun α ↦ compIso_naturality f g α n)

/-- Higher direct images commute with finite pushforward in a commutative square of finite maps. -/
def finiteBCNat {P S P' S' : Scheme.{0}} {fbar : P ⟶ S} {g : S' ⟶ S} {f' : P' ⟶ S'}
    {pb : P' ⟶ P} (h : pb ≫ fbar = f' ≫ g) [IsFinite pb] [IsFinite g] (q : ℕ) :
    smallEtalePushforward pb ⋙ higherDirectImage fbar q ≅
      higherDirectImage f' q ⋙ smallEtalePushforward g :=
  pushforwardLerayNat pb fbar q ≪≫ eqToIso (by rw [h]) ≪≫ compLerayNat f' g q

end WeilConjectures.PoincareDuality.FundSucc.LerayNat


