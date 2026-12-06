-- Prove2me | Definitions.hex_81.hex_71.Def_WeilConjectures_CurveTrace_AcyclicComparisonMaps
-- name    : WeilConjectures_CurveTrace_AcyclicComparisonMaps
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:06:18.00701+00:00
-- url     : https://prove2.me/theorems/8171e9b8-0aec-403d-bfa9-3031c8da6285
-- title:
--   Compatibility of the resolution isomorphisms with a map between resolutions
-- statement:
--   In the setting of the previous file, let $s:A[0]\to K$ and $t:A[0]\to L$ be quasi-isomorphisms into bounded-below complexes and $\varphi:K\to L$ a map with $s\circ\varphi=t$ (diagrammatic order). Then the isomorphism $A[0]\cong K$ given by $s$, followed by the class of $\varphi$, is the isomorphism $A[0]\cong L$ given by $t$.
--
--   The statement carries the hypothesis that $\mathcal C$ has enough injectives (a section variable), which it does not use. The file also declares section variables (an additive functor with invertible units at $K$ and $L$) that no declaration uses; they carry no statement.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatibility of the resolution isomorphisms with a map between resolutions -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.DerivedResolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {A : C} (K L : CochainComplex.Plus C)
  (s : singlePlus A ⟶ K) (t : singlePlus A ⟶ L) [QuasiIso s.hom] [QuasiIso t.hom]
  (φ : K ⟶ L) (hφ : s ≫ φ = t)

include hφ in
theorem resolutionDerivedIso_compare :
    (resolutionDerivedIso K s).hom ≫
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map φ) =
        (resolutionDerivedIso L t).hom := by
  change DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map s) ≫
    DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map φ) =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map t)
  rw [← Functor.map_comp, ← Functor.map_comp, hφ]

variable (F : C ⥤ D) [F.Additive]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj L))]

end WeilConjectures.CurveTrace.DerivedResolution


