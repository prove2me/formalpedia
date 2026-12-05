-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.homologyMap_betaBC_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:56.391178+00:00
-- url     : https://prove2.me/submissions/6eefbc8d-f36d-4016-b46f-697f8b2aee32

import Mathlib
import Definitions.hex_fe.hex_9d.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.homologyMap_betaBC_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi0

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

end Pi0

section Zero

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

/-- Base change on pushforwards through resolutions in degree zero -/
theorem _root_.solution :
    (smallEtalePullback g).map (eZero f R) ≫
        (homologyMapExactIso (smallEtalePullback g)
          (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) 0).inv ≫
        HomologicalComplex.homologyMap (betaBC h R R' ψ) 0 =
      (bcMap h).app F ≫ eZero f' R' := by
  set K := ((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  set K' := ((smallEtalePushforward f').mapHomologicalComplex (ComplexShape.up ℕ)).obj R'.cocomplex
  have hk : (smallEtalePushforward f).map (R.ι.f 0) ≫ K.d 0 1 = 0 := by
    change _ ≫ (smallEtalePushforward f).map (R.cocomplex.d 0 1) = 0
    rw [← Functor.map_comp, InjectiveResolution.ι_f_zero_comp_complex_d, Functor.map_zero]
  have hk' : (smallEtalePushforward f').map (R'.ι.f 0) ≫ K'.d 0 1 = 0 := by
    change _ ≫ (smallEtalePushforward f').map (R'.cocomplex.d 0 1) = 0
    rw [← Functor.map_comp, InjectiveResolution.ι_f_zero_comp_complex_d, Functor.map_zero]
  have e1 : eZero f R = K.liftCycles _ 1 (by simp) hk ≫ K.homologyπ 0 := rfl
  have e2 : eZero f' R' = K'.liftCycles _ 1 (by simp) hk' ≫ K'.homologyπ 0 := rfl
  rw [e1, e2, reassoc_of% (map_liftCycles_homologyπ₀ (smallEtalePullback g) K _ hk),
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    HomologicalComplex.comp_liftCycles_assoc]
  have e : ∀ (k₁ k₂ : (smallEtalePullback g).obj ((smallEtalePushforward f).obj F) ⟶ K'.X 0)
      (h₁ h₂), k₁ = k₂ → K'.liftCycles k₁ 1 (by simp) h₁ = K'.liftCycles k₂ 1 (by simp) h₂ := by
    rintro _ _ _ _ rfl
    rfl
  refine congrArg (· ≫ K'.homologyπ 0) (e _ _ _ _ ?_)
  change _ ≫ (bcMap h).app _ ≫ (smallEtalePushforward f').map (ψ.f 0) = _
  have hn := (bcMap h).naturality (R.ι.f 0)
  simp only [Functor.comp_map] at hn
  erw [reassoc_of% hn, ← Functor.map_comp, hψ]
  rfl

end Zero

section Int

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

end Int

end WeilConjectures.TraceFormula.Proj
end

end
