-- Prove2me | Definitions.hex_a8.hex_f6.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivializationCovers
-- name    : WeilConjectures_TraceFormula_FiniteEtaleTrivializationCovers
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:05:29.710903+00:00
-- url     : https://prove2.me/theorems/a8f6656c-ca06-5b5c-8584-b6a4591bfb8d
-- title:
--   A finite locally constant sheaf is trivialized by a connected finite étale cover
-- statement:
--   Under the representability hypothesis `IsomReprHyp`, for a connected noetherian scheme $U$ and a finite locally constant abelian sheaf $L$, there is a connected finite étale surjective $U'\to U$ on which $L$ becomes constant (`exists_finiteEtale_trivializing`).
-- source:
--   Stacks Project, Tag 0BAL; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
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
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_f0.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCoverMono
import Theorems.hex_9e.hex_c7.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isClopen_isConnected
import Definitions.hex_fa.hex_fc.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivialization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A finite locally constant sheaf is trivialized by a connected finite étale cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TopologicalSpace

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

universe u

theorem exists_finiteEtale_trivializing_of_isomRepr {U : Scheme.{u}} [IsNoetherian U]
    [ConnectedSpace U] (L : SmallEtaleAbelianSheaf U) (hL : IsFiniteLocallyConstant L)
    (hR : ∀ M : Ab.{u + 1}, Finite (ToType M) → IsomRepr L M) :
    ∃ (U' : Scheme.{u}) (π : U' ⟶ U), ConnectedSpace U' ∧ IsFinite π ∧
      AlgebraicGeometry.Etale π ∧ Surjective π ∧
      ∃ M : Ab.{u + 1}, Finite (ToType M) ∧ Nonempty ((smallEtalePullback π).obj L ≅ cst U' M) := by
  obtain ⟨Pr⟩ := hL
  obtain ⟨u₀⟩ : Nonempty U := inferInstance
  obtain ⟨j₀, x₀, -⟩ := Pr.cover.exists_eq u₀
  let M := Pr.coefficient j₀
  have hM : Finite (ToType M) := Pr.coefficient_finite j₀
  obtain ⟨P, p, hpf, hpe, ⟨φ⟩, hlift⟩ := hR M hM
  have hj₀ : AlgebraicGeometry.Etale (Pr.cover.f j₀) := Pr.cover.map_prop j₀
  obtain ⟨g, -⟩ := hlift _ (Pr.cover.f j₀) hj₀ ⟨Pr.pullbackIso j₀⟩
  have : Nonempty P := ⟨g x₀⟩

  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian P := ⟨⟩
  obtain ⟨Z, hZc, hZconn⟩ := exists_isClopen_isConnected (α := P)
  let V : P.Opens := ⟨Z, hZc.isOpen⟩
  have hVf : IsFinite V.ι := isFinite_ι_of_isClosed V hZc.isClosed
  let π : (V : Scheme.{u}) ⟶ U := V.ι ≫ p
  have hπf : IsFinite π := inferInstance
  have hπe : AlgebraicGeometry.Etale π := inferInstance
  have hconn : ConnectedSpace (V : Scheme.{u}) :=
    Subtype.connectedSpace hZconn
  have hsurj : Surjective π := by
    have hcl : IsClopen (Set.range π) := ⟨π.isClosedMap.isClosed_range, π.isOpenMap.isOpen_range⟩
    obtain ⟨z, hz⟩ := hZconn.nonempty
    have hne : (Set.range π).Nonempty := ⟨π ⟨z, hz⟩, ⟨z, hz⟩, rfl⟩
    exact ⟨Set.range_eq_univ.1 (hcl.eq_univ hne)⟩
  refine ⟨V, π, hconn, hπf, hπe, hsurj, M, hM, ⟨?_⟩⟩
  exact (smallEtalePullbackComp V.ι p).app L ≪≫ (smallEtalePullback V.ι).mapIso φ ≪≫
    (smallEtalePullbackConstantIso V.ι).app M

theorem exists_finiteEtale_trivializing (hR : IsomReprHyp) {U : Scheme.{0}} [IsNoetherian U]
    [ConnectedSpace U] (L : SmallEtaleAbelianSheaf U) (hL : IsFiniteLocallyConstant L) :
    ∃ (U' : Scheme.{0}) (π : U' ⟶ U), ConnectedSpace U' ∧ IsFinite π ∧
      AlgebraicGeometry.Etale π ∧ Surjective π ∧
      ∃ M : Ab.{1}, Finite (ToType M) ∧
        Nonempty ((smallEtalePullback π).obj L ≅
          (constantSheaf (smallEtaleSiteTopology U') Ab.{1}).obj M) :=
  exists_finiteEtale_trivializing_of_isomRepr L hL fun M hM ↦ hR U L hL M hM

end WeilConjectures.TraceFormula.Finiteness


