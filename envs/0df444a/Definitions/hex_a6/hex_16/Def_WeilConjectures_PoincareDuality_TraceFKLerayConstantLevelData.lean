-- Prove2me | Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:25:03.08008+00:00
-- url     : https://prove2.me/theorems/a61606a7-bce3-5549-b0d0-6c23a5273eba
-- title:
--   The constant level system
-- statement:
--   Here `lerayShriekAb j p` $=Rp_*\circ j_!$ is compactly supported pushforward along an open $j:X\to P$ followed by $p:P\to S$, and `constantLevelComplex ℓ X` the system of constant sheaves $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ in degree 0.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
import Definitions.hex_1d.hex_56.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbBounds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The constant level system -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue


open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
local instance shriekFiniteLimitsConstantLevel {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

private lemma nsmul_id_of_iso {C : Type*} [Category* C] [Preadditive C]
    {A B : C} (e : A ≅ B) (n : ℕ) (h : n • 𝟙 B = 0) : n • 𝟙 A = 0 := by
  have h' : e.hom ≫ (n • 𝟙 B) ≫ e.inv = n • 𝟙 A := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [← h', h, Limits.zero_comp, Limits.comp_zero]

/-- The system of constant sheaves `Λ_ν` in degree 0. -/
abbrev constantLevelComplex (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) :=
  CurveTr.Dsh ℓ X ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0

end WeilConjectures.PoincareDuality.TraceFK


