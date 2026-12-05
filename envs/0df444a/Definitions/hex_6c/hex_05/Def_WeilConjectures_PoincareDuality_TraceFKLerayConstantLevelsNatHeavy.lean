-- Prove2me | Definitions.hex_6c.hex_05.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelsNatHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelsNatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T22:53:30.556987+00:00
-- url     : https://prove2.me/theorems/6c05a34d-8586-5453-bdd2-7d96d1c54dee
-- title:
--   Leray for compactly supported pushforward on constant systems
-- statement:
--   `lerayConstantLevelsNatIso`: for compactified $f:X\to Y$ over $S$, compactly supported pushforward of the constant system along $X\to S$ is that along $Y\to S$ of that along $f$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_bb.hex_47.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isLE
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
import Definitions.hex_a0.hex_1b.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNatHeavy
import Definitions.hex_5b.hex_82.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelsNat

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayConstantNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Leray for compactly supported pushforward on constant systems -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Leray composition for compactly supported pushforward of the constant system. -/
def lerayConstantLevelsNatIso {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤))) :
    CurveTr.Dsh ℓ X ⋙ derivedShriekHigher j p (2 * ((d : ℤ) + (e : ℤ))) ≅
      CurveTr.Dsh ℓ X ⋙ derivedShriekHigher i r (2 * (e : ℤ)) ⋙
        derivedShriekHigher k q (2 * (d : ℤ)) := by
  let E := constantLevelComplex ℓ X
  have he' : (((2 * e : ℕ) : ℤ)) = 2 * (e : ℤ) := by push_cast; rfl
  letI (x : ℕ) : ((lerayShriekAb i r).obj (E.obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
    he' ▸ WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isLE i r hr e ℓ he hY x
  let a := lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS
    E (WeilConjectures.PoincareDuality.TraceFK.constantLevelComplex_isLevel ℓ X) (WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isPrimary ℓ i r)
  have hsum : (((2 * e : ℕ) : ℤ)) + 2 * (d : ℤ) = 2 * ((d : ℤ) + (e : ℤ)) := by rw [he']; ring
  have h₁ := a
  rw [hsum, he'] at h₁
  let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))
  let HY := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (2 * (e : ℤ))
  let B := E ⋙ lerayShriekAb i r ⋙ HY
  let b := exactPlusSingleNatIso (shriek k) 0
  exact h₁ ≪≫ Functor.isoWhiskerLeft B
    (Functor.isoWhiskerRight b.symm (WeilConjectures.TraceFormula.Proj.derivedPush q ⋙ H))

end WeilConjectures.PoincareDuality.TraceFK


