-- Prove2me | Definitions.hex_81.hex_f0.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNatHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayTopReadNatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T20:05:29.594681+00:00
-- url     : https://prove2.me/theorems/81f0594d-329a-5fc5-8988-5d1415202e35
-- title:
--   Reading the top degree of compactly supported pushforward
-- statement:
--   `lerayShriekTopReadNatIso`: $H^{2d}(Rp_*j_!E)\cong R^{2d}p_!H^0(E)$ for $E$ concentrated in degrees $\le0$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, § 1, “Composition of Trace Mappings”, p. 137 (PDF p. 153): the vanishing theorem and the Leray spectral sequence give R^{2d(X/S)} f_! ≅ R^{2d(T/S)} h_! R^{2d(X/T)} g_!. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2d.hex_4f.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCornerNatHeavy
import Definitions.hex_b2.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNat

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesFiniteLimitsShriekLerayTopReadNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reading the top degree of compactly supported pushforward -/

open private WeilConjectures.PoincareDuality.TraceFK.shriek_preserves_isLE from Definitions.hex_b2.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)

namespace WeilConjectures.PoincareDuality.TraceFK
open private shriek_preserves_isLE from Definitions.hex_b2.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNat

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 300000 in

/-- The top degree of compactly supported pushforward of a complex bounded above by 0. -/
def lerayShriekTopReadNatIso {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℕ)
    [∀ x, (E.obj x).IsLE (e : ℤ)]
    (hE : ∀ (x : D) (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (E.obj x)) = 0) :
    let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S)
      ((e : ℤ) + 2 * (d : ℤ))
    let H0 := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))
    let HX := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf X) (e : ℤ)
    E ⋙ lerayShriekAb j p ⋙ H ≅
      E ⋙ HX ⋙ shriek j ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush p ⋙ H0 := by
  let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((e : ℤ) + 2 * (d : ℤ))
  let HX := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf X) (e : ℤ)
  let HP := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf P) (e : ℤ)
  let J := pullPlus (shriek j)
  let F := derivedPush p
  let L := E ⋙ J
  let U := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) (e : ℤ)
  letI (x : D) : (L.obj x).IsLE (e : ℤ) := shriek_preserves_isLE j (E.obj x) (e : ℤ)
  let a := lerayShriekAbCornerNatIso j p hp d ℓ hd hℓ E (e : ℤ) hE
  let b := topTruncationNatIso L (e : ℤ)
  let c := exactPlusHomologyNatIso (shriek j) (e : ℤ)
  let m := rightDerivedSingleHomologyNatIso (smallEtalePushforward p) e (2 * d)
  have he : (((2 * d : ℕ) : ℤ)) = 2 * (d : ℤ) := by push_cast; rfl
  rw [he] at m
  exact a ≪≫ Functor.isoWhiskerRight b (F ⋙ H) ≪≫
    (Functor.associator L HP (U ⋙ F ⋙ H)).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator E J HP ≪≫ Functor.isoWhiskerLeft E c)
      (U ⋙ F ⋙ H) ≪≫
    Functor.isoWhiskerLeft (E ⋙ HX ⋙ shriek j) m

end WeilConjectures.PoincareDuality.TraceFK


