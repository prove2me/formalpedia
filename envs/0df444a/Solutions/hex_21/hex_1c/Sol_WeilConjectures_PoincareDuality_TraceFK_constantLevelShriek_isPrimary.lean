-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isPrimary
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:10:01.115128+00:00
-- url     : https://prove2.me/submissions/977eb07d-a3fb-473c-b43f-5e55dbf43954

import Mathlib
import Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData
import Definitions.hex_ea.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKLerayForgetCoefficientsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isPrimary`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsConstantLevel

open private WeilConjectures.PoincareDuality.TraceFK.nsmul_id_of_iso from Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

namespace WeilConjectures.PoincareDuality.TraceFK
open private nsmul_id_of_iso from Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

set_option backward.isDefEq.respectTransparency.types false in

/-- Compactly supported pushforward of constants is ℓ-primary -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) (ν : ℕ) (a : ℤ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
      ((constantLevelComplex ℓ X ⋙ lerayShriekAb j p).obj ν)) = 0 := by
  let n := ℓ ^ (ν + 1)
  let : NeZero n := ⟨pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)⟩
  let G := constSheaf n X
  let L := (DerivedCategory.Plus.singleFunctor (Sheaves X n) 0).obj G
  let e := ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0).mapIso
    (levelC0 (X := X) n)).symm ≪≫ ((exactPlusSingleNatIso (forgetFunctor X n) 0).app G).symm
  obtain ⟨b⟩ := forgetLerayShriek n j p L
  let c := (DerivedCategory.Plus.homologyFunctor _ a).mapIso
    ((lerayShriekAb j p).mapIso e ≪≫ b.symm) ≪≫
    (exactPlusHomologyNatIso (forgetFunctor Y n) a).app ((RfShriekΛ n j p).obj L)
  exact ⟨ν + 1, nsmul_id_of_iso c n (Coefficients.forget_killed Y n _)⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end
