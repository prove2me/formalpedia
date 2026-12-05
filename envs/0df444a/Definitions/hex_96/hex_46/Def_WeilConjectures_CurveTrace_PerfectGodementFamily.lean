-- Prove2me | Definitions.hex_96.hex_46.Def_WeilConjectures_CurveTrace_PerfectGodementFamily
-- name    : WeilConjectures_CurveTrace_PerfectGodementFamily
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:53.519967+00:00
-- url     : https://prove2.me/theorems/9646ee40-9b8a-526a-ac28-675d123271dd
-- title:
--   Stalks at all points and products of skyscrapers
-- statement:
--   `fibres X`: a sheaf to the family of its stalks at the canonical geometric points; `familySkyscrapers X`: a family of groups to the product of skyscrapers; `familyHomEquiv`, `familyAdjunction`: the first is left adjoint to the second.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_34.Def_WeilConjectures_CurveTrace_PerfectGodementAcyclic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks at all points and products of skyscrapers -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{0})

/-- The family of stalks at canonical geometric points. -/
def fibres : SmallEtaleAbelianSheaf X ⥤ (Discrete X ⥤ Ab.{1}) where
  obj F := Discrete.functor fun x => (sf (point X x)).obj F
  map φ := Discrete.natTrans fun x => (sf (point X x.as)).map φ

/-- The product of skyscraper sheaves of a family of groups. -/
def familySkyscrapers : (Discrete X ⥤ Ab.{1}) ⥤ SmallEtaleAbelianSheaf X where
  obj M := ∏ᶜ fun x : X => (point X x).skyscraperSheafFunctor.obj (M.obj ⟨x⟩)
  map {M N} φ := Limits.Pi.map fun x =>
    (point X x).skyscraperSheafFunctor.map (φ.app ⟨x⟩)
  map_id M := by apply Pi.hom_ext; intro x; simp
  map_comp φ ψ := by apply Pi.hom_ext; intro x; simp

/-- The adjunction bijection between stalk families and skyscraper products. -/
def familyHomEquiv (F : SmallEtaleAbelianSheaf X) (M : Discrete X ⥤ Ab.{1}) :
    ((fibres X).obj F ⟶ M) ≃ (F ⟶ (familySkyscrapers X).obj M) where
  toFun φ := Pi.lift fun x => (point X x).skyscraperSheafAdjunction.homEquiv _ _ (φ.app ⟨x⟩)
  invFun ψ := Discrete.natTrans fun x =>
    ((point X x.as).skyscraperSheafAdjunction.homEquiv _ _).symm
      (ψ ≫ Pi.π _ x.as)
  left_inv φ := by apply NatTrans.ext; funext ⟨x⟩; simp
  right_inv ψ := by apply Pi.hom_ext; intro x; simp

/-- Stalks at all points are left adjoint to products of skyscrapers. -/
def familyAdjunction : fibres X ⊣ familySkyscrapers X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := familyHomEquiv X
      homEquiv_naturality_left_symm := by
        intro F F' M f g
        apply NatTrans.ext
        funext ⟨x⟩
        simp [familyHomEquiv, fibres, Adjunction.homEquiv_naturality_left_symm]
      homEquiv_naturality_right := by
        intro F M N φ ψ
        apply Pi.hom_ext
        intro x
        simp [familyHomEquiv, familySkyscrapers, Adjunction.homEquiv_naturality_right] }

end WeilConjectures.CurveTrace.Godement


