-- Prove2me | Definitions.hex_1a.hex_47.Def_WeilConjectures_CurveTrace_LccCover
-- name    : WeilConjectures_CurveTrace_LccCover
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:34.362052+00:00
-- url     : https://prove2.me/theorems/1a477554-051f-5e1e-aac7-e6d72c512867
-- title:
--   Trivializing covers of a finite locally constant étale sheaf
-- statement:
--   Let $U$ be a scheme and $L$ an abelian sheaf on its small étale site. A `TrivializingCover L` is a finite étale surjective map $\pi:U'\to U$ with $U'$ connected, a finite abelian group $M$ and an isomorphism $\pi^*L\simeq M_{U'}$ with the constant sheaf.
--   - The unit $L\to\pi_*\pi^*L$ is a monomorphism (`mono_unit`).
--   - If $n\cdot\mathrm{id}_L=0$ then $n\cdot\mathrm{id}=0$ on the constant sheaf $M_{U'}$ (`nsmul_id_const`).
-- source:
--   SGA 4, Exp. IX, §2 (locally constant sheaves become constant on a finite étale cover); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Module.ZMod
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
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_fa.hex_fc.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivialization
import Definitions.hex_f0.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCoverMono

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Trivializing covers of a finite locally constant étale sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale.LocConstU
open WeilConjectures.Etale

variable {U : Scheme.{0}}

structure TrivializingCover (L : SmallEtaleAbelianSheaf U) where
  U' : Scheme.{0}
  π : U' ⟶ U
  connected : ConnectedSpace U'
  finite : IsFinite π
  etale : AlgebraicGeometry.Etale π
  surjective : Surjective π
  M : Ab.{1}
  finiteM : Finite (ToType M)
  iso : (smallEtalePullback π).obj L ≅ cst U' M

variable {L : SmallEtaleAbelianSheaf U}

theorem TrivializingCover.mono_unit (t : TrivializingCover L) :
    Mono ((smallEtalePullbackPushforwardAdjunction t.π).unit.app L) := by
  have : IsFinite t.π := t.finite
  have : AlgebraicGeometry.Etale t.π := t.etale
  exact mono_unit_pushforward_pullback t.π t.surjective L

theorem TrivializingCover.nsmul_id_const (t : TrivializingCover L) {n : ℕ} (hn : n • 𝟙 L = 0) :
    n • 𝟙 (const t.U' t.M) = 0 := by
  have hpull : n • 𝟙 ((smallEtalePullback t.π).obj L) = 0 := by
    rw [← (smallEtalePullback t.π).map_id, ← Functor.map_nsmul, hn, Functor.map_zero]
  rw [← t.iso.inv_hom_id, ← Preadditive.comp_nsmul, ← Category.id_comp t.iso.hom,
    ← Preadditive.nsmul_comp, hpull]
  simp

end WeilConjectures.CurveTrace


