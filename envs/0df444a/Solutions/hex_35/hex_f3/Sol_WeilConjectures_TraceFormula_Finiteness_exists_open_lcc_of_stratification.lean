-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_open_lcc_of_stratification
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:59:24.87602+00:00
-- url     : https://prove2.me/submissions/84acd39a-4268-4816-92b1-533b9428ca72

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_a2.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_open_lcc_of_stratification`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open CategoryTheory Limits

namespace FiniteFields.Etale

open AlgebraicGeometry Topology

universe u

noncomputable section

namespace ConstructibleEtaleStratification

variable {X Y : Scheme.{u}}

attribute [instance] finite_ι map_isImmersion

theorem range_locallyClosed (S : ConstructibleEtaleStratification X) (i : S.ι) :
    IsLocallyClosed (Set.range (S.map i)) :=
  (S.map i).isLocallyClosed_range

end ConstructibleEtaleStratification

end

end FiniteFields.Etale

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false in

/-- A sheaf finite locally constant on the strata of a stratification is so on a nonempty open -/
theorem _root_.solution {X : Scheme.{u}} [IsIntegral X]
    {G : SmallEtaleAbelianSheaf X} (S : ConstructibleEtaleStratification X)
    (hS : ∀ i, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj G)) :
    ∃ O : X.Opens, (O : Set X).Nonempty ∧
      IsFiniteLocallyConstant ((smallEtalePullback O.ι).obj G) := by
  obtain ⟨i, hi⟩ : ∃ i, genericPoint X ∈ Set.range (S.map i) := by
    have : genericPoint X ∈ ⋃ i, Set.range (S.map i) := by rw [S.iUnion_range]; trivial
    exact Set.mem_iUnion.mp this
  obtain ⟨V, C, hV, hC, hVC⟩ := S.range_locallyClosed i
  have hCuniv : C = Set.univ := by
    have hη : genericPoint X ∈ C := by rw [hVC] at hi; exact hi.2
    have h1 : closure ({genericPoint X} : Set X) ⊆ C :=
      hC.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη)
    rw [(genericPoint_spec X).def] at h1
    exact Set.eq_univ_of_univ_subset h1
  have hrange : Set.range (S.map i) = V := by rw [hVC, hCuniv, Set.inter_univ]
  let O : X.Opens := ⟨V, hV⟩
  have hsub : Set.range (S.map i) ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι, hrange]; rfl
  let g := IsOpenImmersion.lift O.ι (S.map i) hsub
  have hg : g ≫ O.ι = S.map i := IsOpenImmersion.lift_fac _ _ _
  have : IsImmersion (g ≫ O.ι) := by rw [hg]; infer_instance
  have : IsImmersion g := IsImmersion.of_comp g O.ι
  have hsurj : Function.Surjective g := by
    intro y
    have hy : O.ι y ∈ Set.range (S.map i) := by
      have h0 : O.ι y ∈ Set.range O.ι := ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι] at h0
      rw [hrange]; exact h0
    · obtain ⟨x, hx⟩ := hy
      refine ⟨x, O.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hg, hx]
  have : Surjective g := ⟨hsurj⟩
  have : IsClosedImmersion g :=
    IsClosedImmersion.of_isPreimmersion g (by rw [hsurj.range_eq]; exact isClosed_univ)
  have : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  refine ⟨O, ⟨genericPoint X, by change genericPoint X ∈ V; rw [← hrange]; exact hi⟩, ?_⟩
  exact isFiniteLocallyConstant_pullback_of_fac (inv g) (S.map i)
    (by rw [← hg, IsIso.inv_hom_id_assoc]) (hS i)

end WeilConjectures.TraceFormula.Finiteness
end

end
