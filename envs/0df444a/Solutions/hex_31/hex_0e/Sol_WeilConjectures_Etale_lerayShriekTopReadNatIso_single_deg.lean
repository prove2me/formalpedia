-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekTopReadNatIso_single_deg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:04.274758+00:00
-- url     : https://prove2.me/submissions/575f0d86-bc7f-4e3e-a3d7-f3c0418c7237

import Mathlib
import Definitions.hex_6a.hex_3b.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoSingleDefs
import Theorems.hex_5e.hex_4c.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_hom_app
import Theorems.hex_c3.hex_2c.Thm_WeilConjectures_Homological_exactPlusSingle_homology
import Theorems.hex_0d.hex_60.Thm_WeilConjectures_Homological_homology_injective_isLE
import Theorems.hex_ce.hex_79.Thm_WeilConjectures_Homological_topKappa_homology

attribute [local instance] WeilConjectures.Etale.tsShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekTopReadNatIso_single_deg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso lerayShriekTopReadNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Top reading of a diagram concentrated in degree $n$ -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (e : ℕ)
    [∀ x, ((G ⋙ DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj x).IsLE (e : ℤ)]
    [∀ x, (((G ⋙ DerivedCategory.Plus.singleFunctor _ (e : ℤ)) ⋙ pullPlus (shriek j)).obj x).IsLE (e : ℤ)]
    (h₁ : ∀ (x : D) (i : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj
      ((G ⋙ DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj x)) = 0) (x : D) :
    (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ (G ⋙ DerivedCategory.Plus.singleFunctor _ (e : ℤ))
        e h₁).hom.app x =
      (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map ((derivedPush p).map
        ((exactPlusSingleNatIso (shriek j) (e : ℤ)).hom.app (G.obj x) ≫
          (DerivedCategory.Plus.singleFunctor _ (e : ℤ)).map
            ((shriek j).map ((sH (e : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).inv.app (G.obj x))))) ≫
        (topReadShiftIso (smallEtalePushforward p) e d).hom.app
          ((shriek j).obj ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj
            ((G ⋙ DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj x))) := by
  rw [lerayShriekTopReadNatIso_hom_app]
  congr 3
  have : ((𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf P))).obj
      (((G ⋙ DerivedCategory.Plus.singleFunctor _ (e : ℤ)) ⋙ pullPlus (shriek j)).obj x)).IsLE (e : ℤ) :=
    inferInstanceAs ((((G ⋙ DerivedCategory.Plus.singleFunctor _ (e : ℤ)) ⋙
      pullPlus (shriek j)).obj x).IsLE (e : ℤ))
  apply homology_injective_isLE
  rw [← cancel_mono ((sH (e : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf P)).hom.app _)]
  have kh := topKappa_homology ((G ⋙ DerivedCategory.Plus.singleFunctor _ (e : ℤ)) ⋙ pullPlus (shriek j))
    (e : ℤ) x
  have eh := exactPlusSingle_homology (shriek j) (e : ℤ) (G.obj x)
  simp only [Functor.map_comp, Category.assoc]
  have n1 := (sH (e : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf P)).hom.naturality
    ((exactPlusHomologyNatIso (shriek j) (e : ℤ)).hom.app
      ((G ⋙ DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj x))
  have n2 := (sH (e : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf P)).hom.naturality
    ((shriek j).map ((sH (e : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).inv.app (G.obj x)))
  simp only [Functor.comp_map, Functor.id_map] at n1 n2
  erw [n1, n2, ← Functor.map_comp_assoc, reassoc_of% kh, reassoc_of% eh,
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end WeilConjectures.Etale
end

end
