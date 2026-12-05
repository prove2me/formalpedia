-- Prove2me | solution 1 for WeilConjectures.Homological.iota_map_mapHomotopyCategoryPlusAdjunction_unit_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:09.142483+00:00
-- url     : https://prove2.me/submissions/6848f590-e2ce-4c8a-a57b-2dba547e7055

import Mathlib
import Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.iota_map_mapHomotopyCategoryPlusAdjunction_unit_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Homological

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] {ι : Type*}

section Homotopie

variable (adj : F ⊣ G) (c : ComplexShape ι)
  [(HomotopyCategory.quotient C c).IsLocalization (HomologicalComplex.homotopyEquivalences C c)]
  [(HomotopyCategory.quotient D c).IsLocalization (HomologicalComplex.homotopyEquivalences D c)]

end Homotopie

section Plus

variable (adj : F ⊣ G)
  [(HomotopyCategory.quotient C (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ))]
  [(HomotopyCategory.quotient D (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences D (ComplexShape.up ℤ))]

/-- The unit on bounded below homotopy categories is the unit on homotopy categories -/
theorem _root_.solution (X : HomotopyCategory.Plus C) :
    (HomotopyCategory.Plus.ι C).map ((mapHomotopyCategoryPlusAdjunction adj).unit.app X) =
      (mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).unit.app
        ((HomotopyCategory.Plus.ι C).obj X) := by
  refine (Adjunction.map_restrictFullyFaithful_unit_app
    (mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ))
    (HomotopyCategory.Plus.fullyFaithfulι C) (HomotopyCategory.Plus.fullyFaithfulι D)
    (L := F.mapHomotopyCategoryPlus) (R := G.mapHomotopyCategoryPlus)
    (Iso.refl _) (Iso.refl _) X).trans ?_
  simp only [Iso.refl_hom, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]

end Plus

end WeilConjectures.Homological
end

end
