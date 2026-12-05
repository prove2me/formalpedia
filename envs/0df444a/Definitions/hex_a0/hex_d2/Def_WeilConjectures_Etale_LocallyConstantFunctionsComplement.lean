-- Prove2me | Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
-- name    : WeilConjectures_Etale_LocallyConstantFunctionsComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:25:33.113915+00:00
-- url     : https://prove2.me/theorems/a0d2e490-bb34-5404-a0d5-fa5dcb789f8d
-- title:
--   Naturality of H⁰ of a constant sheaf as locally constant functions
-- statement:
--   For a scheme $X$ and a map of abelian groups $A\to B$, the identification $H^0(X_{\mathrm{et}},A_X)\simeq\{\text{locally constant }X\to A\}$ is natural in $A$ (`H0Equiv_naturality`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_Etale_LocallyConstantFunctions`, holding declarations of the same source module that the published file lacks.
-- source:
--   SGA 4, Exp. VII, §2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of H⁰ of a constant sheaf as locally constant functions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X : Scheme.{u}} (A : Ab.{u + 1})

section Sheaf

variable {A}

variable {V : X.Etale} {R : Sieve V} (hR : R ∈ Scheme.smallEtaleTopology X V)
  {x : Presieve.FamilyOfElements (LCpre A ⋙ forget AddCommGrpCat) R.arrows}

end Sheaf

variable {A} {B : Ab.{u + 1}} (h : A ⟶ B)

variable (X) in
theorem H0Equiv_naturality
    (x : FiniteFields.Etale.SmallEtaleCohomology X (WeilConjectures.Etale.const X A) 0) :
    H0Equiv X B (Sheaf.H.map ((constantSheaf (Scheme.smallEtaleTopology X) Ab.{u + 1}).map h) 0 x) =
      (H0Equiv X A x).map h := by
  simp only [H0Equiv, AddEquiv.trans_apply]
  rw [← Sheaf.H.equiv₀_naturality]
  change ((constantSheaf (Scheme.smallEtaleTopology X) Ab.{u + 1}).map h ≫ phiLC B).hom.app _ _ =
    (phiLC A ≫ LCmap h).hom.app _ _
  rw [constMap_phiLC]

end WeilConjectures.Etale.LocConstU


