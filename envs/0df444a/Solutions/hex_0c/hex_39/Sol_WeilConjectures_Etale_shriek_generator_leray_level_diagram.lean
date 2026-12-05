-- Prove2me | solution 1 for WeilConjectures.Etale.shriek_generator_leray_level_diagram
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:05:17.558814+00:00
-- url     : https://prove2.me/submissions/6ff44261-d9d9-4ec3-82c5-9b8e3481680e

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriek_generator_leray_level_diagram`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
universe u v
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.CoefficientComplex
open WeilConjectures.CurveTrace.CoefficientComplex.Coefficients

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

private theorem map_killed {C : Type u} {D : Type v} [hC : Category C] [hD : Category D]
    [hPC : Preadditive C] [hPD : Preadditive D]
    (F : C ⥤ D) [hF : F.Additive] (n : ℕ) (A : C)
    (hA : n • 𝟙 A = 0) : n • 𝟙 (F.obj A) = 0 := by
  rw [← F.map_id, ← CategoryTheory.Functor.map_nsmul, hA, CategoryTheory.Functor.map_zero]

private theorem lam_killed (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (ν : ℕ) :
    (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The generators form a diagram of torsion levels -/
theorem _root_.solution
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {U V : Scheme.{0}}
    (j : V ⟶ U) [hj : Etale j] :
    LerayLevelDiagram
      (CurveTr.Dsh ℓ U ⋙ restr j ⋙ shriekSh j ⋙
        DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0) := by
  intro ν
  let n := ℓ ^ (ν + 1)
  have hn : NeZero n := ⟨pow_ne_zero _ (Nat.Prime.ne_zero hℓ.out)⟩
  let G : SmallEtaleAbelianSheaf U := shriekGen ℓ j ν
  have hconst : n • 𝟙 (const U (Lam.{0} ℓ ν)) = 0 :=
    map_killed (constantSheaf (smallEtaleSiteTopology U) Ab.{1}) n
      (Lam.{0} ℓ ν) (lam_killed ℓ ν)
  have hG : n • 𝟙 G = 0 :=
    map_killed (shriekSh j) n _ (map_killed (restr j) n _ hconst)
  let N : Sheaves U n := liftSheaf U n ⟨G, hG⟩
  let L := (DerivedCategory.Plus.singleFunctor (Sheaves U n) 0).obj N
  let a := (exactPlusSingleNatIso (forgetFunctor U n) 0).app N
  refine ⟨n, hn, L, ⟨?_⟩⟩
  change (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj G ≅
    (exactDerivedPlusFunctor (forgetFunctor U n)).obj L
  exact a.symm

end WeilConjectures.Etale
end

end
