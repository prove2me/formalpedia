-- Prove2me | Definitions.hex_79.hex_4a.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevelsHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayNativeLevelsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T23:26:01.121983+00:00
-- url     : https://prove2.me/theorems/794a212e-1dfa-5651-bf45-f8be2cff2765
-- title:
--   Leray for native compactly supported higher direct images
-- statement:
--   `lerayNativeLevelsNatIso`: the Leray composition, in terms of native higher direct images with compact support.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6c.hex_05.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelsNatHeavy
import Definitions.hex_07.hex_49.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevels

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesFiniteLimitsShriekLerayNativeLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Leray for native compactly supported higher direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)


namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Leray composition for native compactly supported higher direct images. -/
def lerayNativeLevelsNatIso {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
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
    CurveTr.Dsh ℓ X ⋙ RfShriek.higher j p (2 * (d + e)) ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e) ⋙ RfShriek.higher k q (2 * d) := by
  let a := shriekHigherNatIso j p (2 * (d + e))
  let b := shriekHigherNatIso i r (2 * e)
  let c := shriekHigherNatIso k q (2 * d)
  have E := lerayConstantLevelsNatIso w j p k q i r hp hq hr h d e ℓ hd he hY hS
  have hsum : (((2 * (d + e) : ℕ) : ℤ)) = 2 * ((d : ℤ) + (e : ℤ)) := by push_cast; rfl
  have hd' : (((2 * d : ℕ) : ℤ)) = 2 * (d : ℤ) := by push_cast; rfl
  have he' : (((2 * e : ℕ) : ℤ)) = 2 * (e : ℤ) := by push_cast; rfl
  rw [← hsum, ← he', ← hd'] at E
  exact Functor.isoWhiskerLeft _ a.symm ≪≫ E ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight b _ ≪≫
      Functor.isoWhiskerLeft _ c)

end WeilConjectures.PoincareDuality.TraceFK


