-- Prove2me | solution 1 for SphereOddDegree.chainCxZMod2_iCycles_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:32:57.335631+00:00
-- url     : https://prove2.me/submissions/76571050-5b41-4103-a06c-eccdab4152b6

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Theorems.hex_b6.hex_21.Thm_SphereOddDegree_moduleInjective_ZMod2

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (n : ℕ) :
    ∃ s : (chainCxZMod2 X).X n ⟶ (chainCxZMod2 X).cycles n,
      (chainCxZMod2 X).iCycles n ≫ s = 𝟙 ((chainCxZMod2 X).cycles n) := by
  have : Module.Injective (ZMod 2) ((chainCxZMod2 X).cycles n) :=
    moduleInjective_ZMod2 _
  have : CategoryTheory.Injective ((chainCxZMod2 X).cycles n) :=
    Module.injective_object_of_injective_module (ZMod 2) ((chainCxZMod2 X).cycles n)
  exact ⟨CategoryTheory.Injective.factorThru (𝟙 _) ((chainCxZMod2 X).iCycles n),
    CategoryTheory.Injective.comp_factorThru _ _⟩
end SphereOddDegree
