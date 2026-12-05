-- Prove2me | Definitions.hex_fa.hex_fc.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivialization
-- name    : WeilConjectures_TraceFormula_FiniteEtaleTrivialization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:37:13.380139+00:00
-- url     : https://prove2.me/theorems/fafc17ec-ab47-4607-8032-82b2dc3db5b2
-- title:
--   Representability of the Isom sheaf of a finite locally constant sheaf, as a named hypothesis
-- statement:
--   Let $\underline M_X$ (`cst X M`) denote the constant sheaf with value $M$ on $X_{\mathrm{et}}$.
--   - `IsomRepr L M` (existence part of the representability of $\mathrm{Isom}(\underline M,L)$): there is a finite étale $p:P\to X$ with $p^*L\cong\underline M_P$, through which every étale $w:W\to X$ with $w^*L\cong\underline M_W$ factors.
--   - `IsomReprHyp` is the **hypothesis** that `IsomRepr L M` holds for every scheme (universe $0$), every finite locally constant abelian sheaf $L$ and every finite abelian group $M$. It is a definition; it is not proved here.
--   - An open subscheme that is closed has a finite open immersion.
--
--   The trivialization of finite locally constant sheaves by connected finite étale covers, under this hypothesis, is in a separate file.
-- source:
--   Auxiliary statement of this formalization (standard étale cohomology, no specific source). The representability of the Isom sheaf is kept as a named hypothesis. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Representability of the Isom sheaf of a finite locally constant sheaf, as a named hypothesis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TopologicalSpace

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

universe u

/-- The constant sheaf with value `M` on the small étale site of `X`. -/
abbrev cst (X : Scheme.{u}) (M : Ab.{u + 1}) : SmallEtaleAbelianSheaf X :=
  (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj M

/-- Existence part of the representability of `Isom(M_X, L)`: a finite étale `p : P ⟶ X` with `p^* L ≅ M_P` through which every étale `W ⟶ X` trivializing `L` factors. -/
def IsomRepr {X : Scheme.{u}} (L : SmallEtaleAbelianSheaf X) (M : Ab.{u + 1}) : Prop :=
  ∃ (P : Scheme.{u}) (p : P ⟶ X), IsFinite p ∧ AlgebraicGeometry.Etale p ∧
    Nonempty ((smallEtalePullback p).obj L ≅ cst P M) ∧
    ∀ (W : Scheme.{u}) (w : W ⟶ X), AlgebraicGeometry.Etale w →
      Nonempty ((smallEtalePullback w).obj L ≅ cst W M) → ∃ g : W ⟶ P, g ≫ p = w

/-- The hypothesis that `IsomRepr L M` holds for every scheme, every finite locally constant `L` and every finite `M`. -/
def IsomReprHyp : Prop :=
  ∀ (X : Scheme.{0}) (L : SmallEtaleAbelianSheaf X), IsFiniteLocallyConstant L →
    ∀ (M : Ab.{1}), Finite (ToType M) → IsomRepr L M

lemma isFinite_ι_of_isClosed {P : Scheme.{u}} (V : P.Opens) (hV : IsClosed (V : Set P)) :
    IsFinite V.ι := by
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion V.ι (by
    rw [Scheme.Opens.range_ι]
    exact hV)
  infer_instance

end WeilConjectures.TraceFormula.Finiteness


