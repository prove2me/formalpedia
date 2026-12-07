-- Prove2me | Definitions.hex_2c.hex_f5.Def_WeilConjectures_CurveTrace_PerfectShortExactKernelCone
-- name    : WeilConjectures_CurveTrace_PerfectShortExactKernelCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:35.669188+00:00
-- url     : https://prove2.me/theorems/2cf5eed8-b137-5441-a6c6-cb9f5fbc52ce
-- title:
--   Comparison maps of mapping cones for a short exact sequence of complexes
-- statement:
--   For a short exact sequence $0\to X_1\xrightarrow f X_2\xrightarrow g X_3\to0$ of complexes, the maps $\operatorname{cone}(\operatorname{cone}(f)\to\ldots)\to\operatorname{cone}(g)$ (`shortExactQuotientConeMap`) and $X_1[1]\to\operatorname{cone}(g)$ (`shortExactKernelConeMap`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparison maps of mapping cones for a short exact sequence of complexes -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]
  (S : ShortComplex (CochainComplex C ℤ))

def shortExactQuotientConeMap :
    mappingCone (mappingCone.inr S.f) ⟶ mappingCone S.g :=
  mappingCone.map (mappingCone.inr S.f) S.g (𝟙 _) (mappingCone.descShortComplex S)
    (by simp only [mappingCone.inr_descShortComplex, Category.id_comp])

def shortExactKernelConeMap : S.X₁⟦(1 : ℤ)⟧ ⟶ mappingCone S.g :=
  (mappingCone.rotateHomotopyEquiv S.f).hom ≫ shortExactQuotientConeMap S

variable (hS : S.ShortExact)

end WeilConjectures.CurveTrace


