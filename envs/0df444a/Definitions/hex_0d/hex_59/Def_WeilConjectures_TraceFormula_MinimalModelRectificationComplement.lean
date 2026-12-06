-- Prove2me | Definitions.hex_0d.hex_59.Def_WeilConjectures_TraceFormula_MinimalModelRectificationComplement
-- name    : WeilConjectures_TraceFormula_MinimalModelRectificationComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:34:40.982247+00:00
-- url     : https://prove2.me/theorems/0d596baf-da8c-53e3-a4f9-7949b97505ad
-- title:
--   Rectification of quasi-isomorphism systems from minimal models
-- statement:
--   If minimal models exist (`MinimalModelHyp ℓ`), every system of complexes given up to quasi-isomorphism can be rectified into a strict homotopy system (`htpySystem_of_quasiIsoSystem`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_TraceFormula_MinimalModelRectification`, holding declarations of the same source module that the published file lacks.
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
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
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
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
import Definitions.hex_38.hex_15.Def_FiniteFields_FiniteField_Frobenius
import Definitions.hex_73.hex_c3.Def_FiniteFields_LinearAlgebra_Fredholm
import Definitions.hex_9c.hex_99.Def_FiniteFields_LinearAlgebra_TracePower
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_4e.hex_65.Def_WeilConjectures_Etale_PadicSystemsComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_cd.hex_41.Def_WeilConjectures_Etale_WeilData
import Definitions.hex_b8.hex_e4.Def_WeilConjectures_InverseRoots
import Definitions.hex_74.hex_8f.Def_WeilConjectures_TraceFormula_HomotopyLevelSystem
import Definitions.hex_8f.hex_14.Def_WeilConjectures_TraceFormula_HomotopyLevelSystemComplement
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f3.hex_a5.Def_WeilConjectures_TraceFormula_LevelSystemComplement
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_5e.hex_c2.Def_WeilConjectures_TraceFormula_MatrixComplexComplement
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_46.hex_d8.Def_WeilConjectures_TraceFormula_PerfectModelComplement
import Definitions.hex_34.hex_88.Def_WeilConjectures_WeilAssembly
import Definitions.hex_3f.hex_e5.Def_WeilConjectures_WeilCohomology_Duality
import Definitions.hex_06.hex_5a.Def_WeilConjectures_Zeta
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Rectification of quasi-isomorphism systems from minimal models -/

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Assembly

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {N : ℕ} {Q : QuasiIsoSystem ℓ N} {r : ℕ → ℕ}

theorem htpySystem_of_quasiIsoSystem (hmin : MinimalModelHyp ℓ) (Q : QuasiIsoSystem ℓ N) :
    Nonempty (Rectified Q) :=
  ⟨rectifyOf Q fun ν ↦ Classical.choice (hmin ν N (Q.rk ν) (Q.C ν) (Q.rk_eq_zero ν))⟩

end WeilConjectures.TraceFormula.Minimal


