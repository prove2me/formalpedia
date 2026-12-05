-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.higherDirectImageIsoHomology_toHigher_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:14.338775+00:00
-- url     : https://prove2.me/submissions/b9b58f6e-16e0-45fd-8e10-3f5c40c043d1

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_05.hex_93.Def_WeilConjectures_Etale_HigherDirectImageDerived
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.higherDirectImageIsoHomology_toHigher_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

/-- Higher direct images computed from an injective resolution -/
theorem _root_.solution
    {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) (n : ℕ) :
    toHigherDirectImage f (n + 1) F ≫
      (higherDirectImageIsoHomology f R n).hom.hom =
    relHToHomology (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R n := by
  let a := sheafificationAdjunction (smallEtaleSiteTopology S) Ab.{1}
  let E := (relH (smallEtaleSiteTopology P) (smallEtaleBaseChange f) (n + 1)).obj F
  let D := (pushCx (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R).homology (n + 1)
  let φ : E ⟶ D.obj :=
    relHToHomology (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R n

  change toSheafify (smallEtaleSiteTopology S) E ≫
    ((a.homEquiv E D).symm φ).hom = φ
  have h := (a.homEquiv E D).apply_symm_apply φ
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at h
  exact h

end WeilConjectures.PoincareDuality.TraceFK
end

end
