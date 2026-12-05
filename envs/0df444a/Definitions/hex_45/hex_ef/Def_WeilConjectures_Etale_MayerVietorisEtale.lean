-- Prove2me | Definitions.hex_45.hex_ef.Def_WeilConjectures_Etale_MayerVietorisEtale
-- name    : WeilConjectures_Etale_MayerVietorisEtale
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T09:33:22.650805+00:00
-- url     : https://prove2.me/theorems/45eff290-23b5-470a-a296-0bc2e71e6cd0
-- title:
--   Mayer–Vietoris data on the small étale site
-- statement:
--   Let $X$ be a scheme and $U$, $V$ two objects of its small étale site.
--
--   - Each has a morphism to the terminal object $X$; it is a monomorphism when $U\to X$ is one.
--   - If the images of $U$ and $V$ cover $X$, the two morphisms generate a covering sieve of the terminal object.
--   - The intersection $U\times_XV$ is their fibre product in the small étale site, and the corresponding square is cartesian.
--   - The Mayer–Vietoris short complex $\mathbb Z[U\times_XV]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]$ of abelian étale sheaves, and, when $U\to X$ and $V\to X$ are monomorphisms covering $X$, the boundary $H^q(U\times_XV,G)\to H^{q+1}(X,G)$, are defined by specializing the general construction.
--
--   The exactness statements are those of the general Mayer–Vietoris bundle; they are not restated here.
-- source:
--   Standard; no numbered statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_4c.hex_60.Def_WeilConjectures_Etale_MayerVietoris
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Mayer–Vietoris data on the small étale site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X : Scheme.{u}}

/-- The morphism from an object of the small étale site to the terminal object. -/
def toTermObj (U : X.Etale) : U ⟶ termObj X := (termIsTerminal X).from U

/-- If the structure morphism of `U` is a monomorphism, so is the morphism from `U` to the terminal object of the small étale site. -/
instance mono_toTermObj (U : X.Etale) [Mono U.hom] : Mono (toTermObj U) :=
  ⟨fun {_T} a b _ ↦ MorphismProperty.Over.Hom.ext ((cancel_mono U.hom).1
    ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm))⟩

lemma ofTwoArrows_toTermObj_mem (U V : X.Etale)
    (hUV : Set.range U.hom ∪ Set.range V.hom = Set.univ) :
    Sieve.ofTwoArrows (toTermObj U) (toTermObj V) ∈ smallEtaleSiteTopology X (termObj X) := by
  rw [Sieve.ofTwoArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : x ∈ Set.range U.hom ∪ Set.range V.hom := hUV ▸ Set.mem_univ x
  rcases hx with hx | hx
  · exact Set.mem_iUnion.2 ⟨WalkingPair.left, hx⟩
  · exact Set.mem_iUnion.2 ⟨WalkingPair.right, hx⟩

section

variable (U V : X.Etale)

/-- The intersection of two objects of the small étale site: their fibre product over the terminal object. -/
abbrev etaleInter : X.Etale := pullback (toTermObj U) (toTermObj V)

lemma etaleInter_isPullback :
    IsPullback (pullback.fst (toTermObj U) (toTermObj V)) (pullback.snd (toTermObj U) (toTermObj V))
      (toTermObj U) (toTermObj V) :=
  IsPullback.of_hasPullback _ _

/-- The Mayer–Vietoris short complex of free abelian étale sheaves attached to two objects of the small étale site. -/
abbrev etaleMVShortComplex : ShortComplex (SmallEtaleAbelianSheaf X) :=
  mvShortComplex (smallEtaleSiteTopology X) (pullback.fst (toTermObj U) (toTermObj V))
    (pullback.snd (toTermObj U) (toTermObj V)) (toTermObj U) (toTermObj V)
    (etaleInter_isPullback U V).w

variable [Mono U.hom] [Mono V.hom] (hUV : Set.range U.hom ∪ Set.range V.hom = Set.univ)

include hUV

variable (G : SmallEtaleAbelianSheaf X)

/-- The Mayer–Vietoris boundary map on étale cohomology for two monomorphic objects covering `X`. -/
abbrev etaleMVDelta (q : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (etaleInter U V)) G q →+
      Ext (freeSheaf (smallEtaleSiteTopology X) (termObj X)) G (q + 1) :=
  mvDelta _ G (etaleInter_isPullback U V) (ofTwoArrows_toTermObj_mem U V hUV) q

end

end WeilConjectures.Etale


