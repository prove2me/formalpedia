-- Prove2me | Definitions.hex_a6.hex_89.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkAugmentation
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkAugmentation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:35.578104+00:00
-- url     : https://prove2.me/theorems/a689e317-7733-5bbe-a30f-311374a8c301
-- title:
--   The stalk of the augmentation
-- statement:
--   At a canonical point $x$, the augmentation of the extended Godement resolution of $F$ is the stalk of the sheaf augmentation (`fibreActualRowAugmentation_eq_mapped`).
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_9b.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkTransport
import Definitions.hex_56.hex_94.Def_WeilConjectures_CurveTrace_PerfectParallelNativeClosedCurveAugmentationFactors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk of the augmentation -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0}) (x : X)

theorem fibreActualRowAugmentation_eq_mapped (F : SmallEtaleAbelianSheaf X) :
    fibreActualRowAugmentation X x F =
      ((singleMapHomologicalComplex (sf (point X x)) (ComplexShape.up ℤ) 0).app F).inv ≫
        ((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Normalized.augmentationPlus X F).hom := by
  apply (cancel_mono (fibreActualRowIso X x F).hom).1
  calc
    _ = extendedAugmentation (fibreNatAugmentation X x F) := by
      simp only [fibreActualRowAugmentation, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      rfl
    _ = _ := by
      rw [fibreNatAugmentation_eq_mapped]
      exact (additiveAugmentation_extend_square (sf (point X x))
        (Normalized.augmentation X F)).symm

end WeilConjectures.CurveTrace.CoefficientComplex


