-- Prove2me | Definitions.hex_7a.hex_9a.Def_WeilConjectures_Etale_RfShriekField
-- name    : WeilConjectures_Etale_RfShriekField
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:51.073351+00:00
-- url     : https://prove2.me/theorems/7a9abdb4-4486-5c68-81e6-70bd22040488
-- title:
--   Higher direct images over a separably closed field and cohomology
-- statement:
--   For a morphism $g$ to the spectrum of a separably closed field and a sheaf $G$: if $R^qg_*G=0$ then $H^q(G)=0$ (`subsingleton_H_of_isZero_higherDirectImage`). Auxiliary: sheafification is injective on the final object over a separably closed field.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture, I.8.6 and proof of I.8.8; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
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
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images over a separably closed field and cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

variable {K : Type u} [Field K] [IsSepClosed K] {Y : Scheme.{u}} (g : Y ⟶ SK K)

lemma injective_toSheafify_termObj (P : (SmallEtaleSite (SK K))ᵒᵖ ⥤ Ab.{u + 1}) :
    Function.Injective ((toSheafify (smallEtaleSiteTopology (SK K)) P).app (op (termObj (SK K)))) := by
  intro a b hab
  have : Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology (SK K))
      (toSheafify (smallEtaleSiteTopology (SK K)) P) :=
    Presheaf.isLocallyInjective_toSheafify' (Scheme.smallEtaleTopology (SK K)) P
  have hm := Presheaf.equalizerSieve_mem (Scheme.smallEtaleTopology (SK K))
    (toSheafify (smallEtaleSiteTopology (SK K)) P) a b hab
  have h1 := id_mem_of_mem hm
  simpa using h1

theorem subsingleton_H_of_isZero_higherDirectImage (G : SmallEtaleAbelianSheaf Y) (q : ℕ)
    (h : IsZero ((higherDirectImage g q).obj G)) : Subsingleton (G.H q) := by
  have hT := baseChangeTerminal g (termIsTerminal (SK K))
  refine subsingleton_H_of_ext (smallEtaleSiteTopology Y) hT G q ⟨fun x y ↦ ?_⟩
  have hz : IsZero (((higherDirectImage g q).obj G).obj.obj (op (termObj (SK K)))) :=
    (((evaluation _ _).obj (op (termObj (SK K)))).map_isZero
      ((sheafToPresheaf (smallEtaleSiteTopology (SK K)) Ab.{u + 1}).map_isZero h))
  apply injective_toSheafify_termObj (relHPre g q G)
  exact (AddCommGrpCat.isZero_iff_subsingleton.1 hz).elim _ _

end WeilConjectures.Etale.RfShriek


