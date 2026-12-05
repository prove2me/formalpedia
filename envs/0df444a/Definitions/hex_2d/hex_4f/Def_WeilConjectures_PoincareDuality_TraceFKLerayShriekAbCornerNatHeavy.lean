-- Prove2me | Definitions.hex_2d.hex_4f.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCornerNatHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCornerNatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T18:12:33.699763+00:00
-- url     : https://prove2.me/theorems/2d4fe9f5-c107-5362-bf2a-4f6313eadb65
-- title:
--   The top corner as a natural isomorphism
-- statement:
--   `lerayShriekAbCornerNatIso`: the top-corner identification, natural in the complex.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, § 1, “Composition of Trace Mappings”, p. 137 (PDF p. 153): the vanishing theorem and the Leray spectral sequence give R^{2d(X/S)} f_! ≅ R^{2d(T/S)} h_! R^{2d(X/T)} g_!. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_1d.hex_ad.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_lerayShriekAb_corner
import Definitions.hex_88.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCornerNat

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesFiniteLimitsShriekLerayShriekAbCornerNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The top corner as a natural isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective mapPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The top-corner identification of compactly supported pushforward, natural in the complex. -/
def lerayShriekAbCornerNatIso {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℤ)
    (hE : ∀ (x : D) (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (E.obj x)) = 0) :
    let T := DerivedCategory.Plus.TStructure.t (C := SmallEtaleAbelianSheaf P)
    let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (e + 2 * (d : ℤ))
    let L := E ⋙ mapPlus (shriek j)
    L ⋙ derivedPush p ⋙ H ≅ (L ⋙ T.truncGE e) ⋙ derivedPush p ⋙ H := by
  let T := DerivedCategory.Plus.TStructure.t (C := SmallEtaleAbelianSheaf P)
  let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (e + 2 * (d : ℤ))
  let L := E ⋙ mapPlus (shriek j)
  let η : L ⋙ derivedPush p ⋙ H ⟶ (L ⋙ T.truncGE e) ⋙ derivedPush p ⋙ H :=
    Functor.whiskerRight
      ((Functor.rightUnitor L).inv ≫ Functor.whiskerLeft L (T.truncGEπ e)) (derivedPush p ⋙ H)
  have : ∀ x, IsIso (η.app x) := by
    intro x
    have heq : η.app x = H.map ((derivedPush p).map ((T.truncGEπ e).app (L.obj x))) := by
      simp only [η, NatTrans.comp_app, Functor.whiskerRight_app, Functor.rightUnitor_inv_app,
        Functor.whiskerLeft_app, Category.id_comp, Functor.comp_map]
    rw [heq]
    exact WeilConjectures.PoincareDuality.TraceFK.isIso_lerayShriekAb_corner j p hp d ℓ hd hℓ (E.obj x) (hE x) e
  letI : IsIso η := NatIso.isIso_of_isIso_app η
  exact asIso η

end WeilConjectures.PoincareDuality.TraceFK


