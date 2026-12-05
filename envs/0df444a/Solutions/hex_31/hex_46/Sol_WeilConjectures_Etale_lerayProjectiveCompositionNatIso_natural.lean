-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_natural
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:16.673285+00:00
-- url     : https://prove2.me/submissions/e8bc2b84-be95-4e95-9337-e102d878be78

import Mathlib
import Theorems.hex_ec.hex_85.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_restrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_natural`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveCompositionNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Naturality of the Leray composition isomorphism in the diagram -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {D : Type*} [Category* D]
    (E E' : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE' : LerayLevelDiagram E') (φ : E ⟶ E') :
    Functor.whiskerRight φ (lerayShriekAb j p) ≫
        (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E' hE').hom =
      (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE).hom ≫
        Functor.whiskerRight φ (lerayShriekAb i r ⋙ lerayShriekAb k q) := by
  let Lev : ObjectProperty (DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :=
    fun L ↦ LerayLevelDiagram ((Functor.const (Discrete PUnit.{1})).obj L)
  have hι : LerayLevelDiagram Lev.ι := fun x ↦ x.property ⟨⟨⟩⟩
  have e₁ : lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE =
      Functor.isoWhiskerLeft (Lev.lift E fun x _ ↦ hE x)
        (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h Lev.ι hι) :=
    lerayProjectiveCompositionNatIso_restrict w j p k q i r hp hq hr h (Lev.lift E fun x _ ↦ hE x) Lev.ι hι hE
  have e₂ : lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E' hE' =
      Functor.isoWhiskerLeft (Lev.lift E' fun x _ ↦ hE' x)
        (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h Lev.ι hι) :=
    lerayProjectiveCompositionNatIso_restrict w j p k q i r hp hq hr h (Lev.lift E' fun x _ ↦ hE' x) Lev.ι hι hE'
  rw [e₁, e₂]
  apply NatTrans.ext
  funext x
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  have nat := (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h Lev.ι hι).hom.naturality
    (Lev.fullyFaithfulι.preimage (X := (Lev.lift E fun x _ ↦ hE x).obj x)
      (Y := (Lev.lift E' fun x _ ↦ hE' x).obj x) (φ.app x))
  rw [Functor.comp_map, Functor.comp_map, Lev.fullyFaithfulι.map_preimage] at nat
  exact nat

end WeilConjectures.Etale
end

end
