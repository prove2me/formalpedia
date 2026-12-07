-- Prove2me | solution 1 for WeilConjectures.Etale.restrBaseChangePlus_shriekComp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:10.579157+00:00
-- url     : https://prove2.me/submissions/5074d7bd-6f43-4dc9-9937-af5deb7917ad

import Mathlib
import Theorems.hex_de.hex_24.Thm_WeilConjectures_Etale_shriekBaseChangePlus_paste_vert
import Theorems.hex_b9.hex_5e.Thm_WeilConjectures_Etale_shriekBaseChangePlus_unit

attribute [local instance] WeilConjectures.Etale.o3bc5fhSolShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrBaseChangePlus_shriekComp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (openShriekUnitNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

namespace WeilConjectures.Homological

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {G : A ⥤ C}
  {H : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [G.Additive]
  [H.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁]
  [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂]
  [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
  [PreservesFiniteLimits H]
  [PreservesFiniteColimits H]

end WeilConjectures.Homological

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {U P X U' P' X' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X}
  [IsOpenImmersion jP] {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X}

/-- Restriction of the base change of $(j_Pj)_!$ to $P$ is the base change of $j_!$ -/
theorem _root_.solution (hj : IsPullback vU j' j vP) (hP : IsPullback vP jP' jP vX)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (restrBaseChangePlus hP).hom.app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
        (pullPlus (restr jP')).map ((shriekBaseChangePlus (hj.paste_vert hP)).hom.app K) ≫
        (pullPlus (restr jP')).map ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j'
          jP').hom.app ((pullPlus (smallEtalePullback vU)).obj K)) ≫
        (openShriekUnitNatIso jP').inv.app
          ((pullPlus (shriek j')).obj ((pullPlus (smallEtalePullback vU)).obj K)) =
      (pullPlus (smallEtalePullback vP)).map
          ((pullPlus (restr jP)).map
              ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom.app K) ≫
            (openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj K)) ≫
        (shriekBaseChangePlus hj).hom.app K := by
  set N := (pullPlus (shriek j)).obj K
  have hU := shriekBaseChangePlus_unit hP N
  have hU' : (restrBaseChangePlus hP).hom.app ((pullPlus (shriek jP)).obj N) ≫
      (pullPlus (restr jP')).map ((shriekBaseChangePlus hP).hom.app N) ≫
      (openShriekUnitNatIso jP').inv.app ((pullPlus (smallEtalePullback vP)).obj N) =
      (pullPlus (smallEtalePullback vP)).map ((openShriekUnitNatIso jP).inv.app N) := by
    rw [← cancel_epi ((pullPlus (smallEtalePullback vP)).map ((openShriekUnitNatIso jP).hom.app N)),
      reassoc_of% hU, Iso.hom_inv_id_app, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    rfl
  have nκ := (restrBaseChangePlus hP).hom.naturality
    ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom.app K)
  have nη := (openShriekUnitNatIso jP').inv.naturality ((shriekBaseChangePlus hj).hom.app K)
  have cc : (pullPlus (restr jP')).map ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp
      j' jP').inv.app ((pullPlus (smallEtalePullback vU)).obj K)) ≫
      (pullPlus (restr jP')).map ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j'
        jP').hom.app ((pullPlus (smallEtalePullback vU)).obj K)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj] at nκ nη
  rw [shriekBaseChangePlus_paste_vert hj hP K]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% cc, nη, ← reassoc_of% nκ, reassoc_of% hU']

end WeilConjectures.Etale
end

end
