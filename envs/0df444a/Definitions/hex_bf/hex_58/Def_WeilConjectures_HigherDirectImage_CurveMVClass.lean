-- Prove2me | Definitions.hex_bf.hex_58.Def_WeilConjectures_HigherDirectImage_CurveMVClass
-- name    : WeilConjectures_HigherDirectImage_CurveMVClass
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:05:21.208639+00:00
-- url     : https://prove2.me/theorems/bf582ee5-6fb0-5c41-b209-430a94e6bcdc
-- title:
--   The Mayer–Vietoris class in H¹(X, G_m)
-- statement:
--   For Zariski opens $U,V$ covering a scheme $X$, `opensEt U` is $U$ as an object of the small étale site (whose structure map is a monomorphism), $U\cup V=X$ on images (`range_opensEt_union`), and `mvInter` is $U\times_XV$; for a unit $t$ on $U\times_XV$, the Mayer–Vietoris coboundary gives a class in $H^1(X,\mathbb G_m)$.
-- source:
--   Mayer–Vietoris sequence for étale cohomology (Milne, Lectures on Étale Cohomology, §10); formulation of this project; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_4c.hex_60.Def_WeilConjectures_Etale_MayerVietoris
import Definitions.hex_45.hex_ef.Def_WeilConjectures_Etale_MayerVietorisEtale
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Mayer–Vietoris class in H¹(X, G_m) -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

abbrev opensEt (U : X.Opens) : X.Etale := Scheme.Etale.mk U.ι

instance opensEt_mono (U : X.Opens) : Mono (opensEt U).hom := inferInstanceAs (Mono U.ι)

lemma range_opensEt (U : X.Opens) : Set.range (opensEt U).hom = (U : Set X) := U.range_ι

variable (U V : X.Opens)

lemma range_opensEt_union (hUV : U ⊔ V = ⊤) :
    Set.range (opensEt U).hom ∪ Set.range (opensEt V).hom = Set.univ := by
  rw [range_opensEt, range_opensEt, ← TopologicalSpace.Opens.coe_sup, hUV,
    TopologicalSpace.Opens.coe_top]

abbrev mvInter : Scheme.{0} := (etaleInter (opensEt U) (opensEt V)).left

abbrev mvInterToV : mvInter U V ⟶ V.toScheme :=
  (pullback.snd (toTermObj (opensEt U)) (toTermObj (opensEt V))).left

abbrev mvInterToU : mvInter U V ⟶ U.toScheme :=
  (pullback.fst (toTermObj (opensEt U)) (toTermObj (opensEt V))).left

variable (hUV : U ⊔ V = ⊤)

def mvGmExt (t : Γ(mvInter U V, ⊤)ˣ) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (termObj X)) (Gm X) 1 :=
  etaleMVDelta (opensEt U) (opensEt V) (range_opensEt_union U V hUV) (Gm X) 0
    ((extFreeZeroEquiv _ _ (Gm X)).symm (Gm.mk X t))

def mvGmClass (t : Γ(mvInter U V, ⊤)ˣ) : (Gm X).H 1 :=
  (Ext.mk₀ (freeSheafTerminalIso _ (termIsTerminal X)).inv).comp (mvGmExt U V hUV t) (zero_add 1)

def mvUnit (t : Γ(V.toScheme, ⊤)) (ht : IsUnit ((mvInterToV U V).appTop t)) :
    Γ(mvInter U V, ⊤)ˣ :=
  ht.unit

end WeilConjectures.HigherDirectImage.Curve


