-- Prove2me | Definitions.hex_a4.hex_df.Def_WeilConjectures_PoincareDuality_TraceFKQDivisible
-- name    : WeilConjectures_PoincareDuality_TraceFKQDivisible
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:05:08.361499+00:00
-- url     : https://prove2.me/theorems/a4df465f-0323-558b-8ac6-401eecad7c16
-- title:
--   Multiplication by N is an epimorphism on the constant Q_ℓ/Z_ℓ sheaf
-- statement:
--   For a scheme $U$ and $N\neq0$, multiplication by $N$ is an epimorphism on the constant étale sheaf with value $\mathbb Q_\ell/\mathbb Z_\ell$ (`epi_nsmul_qSh`), as this group is divisible.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Multiplication by N is an epimorphism on the constant Q_ℓ/Z_ℓ sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

noncomputable instance qlzl_divisibleBy : DivisibleBy (QlZl ℓ) ℤ :=
  letI : DivisibleBy ℚ_[ℓ] ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℚ_[ℓ]
  letI : DivisibleBy (QlZl ℓ) ℕ :=
    inferInstanceAs (DivisibleBy (ℚ_[ℓ] ⧸ (PadicInt.subring ℓ).toAddSubgroup) ℕ)
  AddGroup.divisibleByIntOfDivisibleByNat (QlZl ℓ)

lemma epi_nsmul_qSh (U : Scheme.{0}) {N : ℕ} (hN : N ≠ 0) : Epi (N • 𝟙 (qSh ℓ U)) := by
  have hA : Epi (N • 𝟙 (qAb ℓ)) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    have e : ∀ z : ToType (qAb ℓ), (N • 𝟙 (qAb ℓ)) z = N • z := fun z ↦ by
      simp [AddCommGrpCat.hom_nsmul]
    rintro ⟨a⟩
    refine ⟨ULift.up (DivisibleBy.div a (N : ℤ)), (e _).trans ?_⟩
    change ULift.up (N • DivisibleBy.div a (N : ℤ)) = ULift.up a
    rw [← natCast_zsmul, DivisibleBy.div_cancel a (by exact_mod_cast hN)]
  have e2 : N • 𝟙 (qSh ℓ U) =
      (constantSheaf (smallEtaleSiteTopology U) Ab.{1}).map (N • 𝟙 (qAb ℓ)) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rw [e2]
  haveI := Functor.preservesEpimorphisms_of_adjunction
    (constantSheafAdj (smallEtaleSiteTopology U) Ab.{1} (termIsTerminal U))
  infer_instance

end WeilConjectures.PoincareDuality


