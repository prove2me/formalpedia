-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveEdgeNatIso_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:19:56.301857+00:00
-- url     : https://prove2.me/submissions/ce383da8-465e-4919-8eac-9b07ff6707ab

import Mathlib
import Definitions.hex_a0.hex_1b.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNatHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveEdgeNatIso_app`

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

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveEdgeNatIso lerayProjectiveCompositionNatIso lerayShriekTopReadNatIso)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Components of the top-degree Leray edge isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) [hB : ∀ x, ((lerayShriekAb i r).obj (E.obj x)).IsLE (e : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj (E.obj x))) = 0)
    (x : D) :
    haveI : ∀ x, ((E ⋙ lerayShriekAb i r).obj x).IsLE (e : ℤ) := hB
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d e ℓ hd hS E hE ht).hom.app x =
      (Hp _ ((e : ℤ) + 2 * (d : ℤ))).map ((lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE).hom.app x) ≫
      (lerayShriekTopReadNatIso k q hq d ℓ hd hS (E ⋙ lerayShriekAb i r) e ht).hom.app x := by
  simp [lerayProjectiveEdgeNatIso]

end WeilConjectures.Etale
end

end
