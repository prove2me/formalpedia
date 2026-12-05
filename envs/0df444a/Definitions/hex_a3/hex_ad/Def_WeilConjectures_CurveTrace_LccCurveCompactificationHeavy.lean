-- Prove2me | Definitions.hex_a3.hex_ad.Def_WeilConjectures_CurveTrace_LccCurveCompactificationHeavy
-- name    : WeilConjectures_CurveTrace_LccCurveCompactificationHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:08.459733+00:00
-- url     : https://prove2.me/theorems/a3adb287-7b0b-5ffa-9583-a79091b73bf5
-- title:
--   Smooth curves have smooth compactifications with finite boundary
-- statement:
--   For a separated smooth integral curve $c:X\to\operatorname{Spec}k$ over a perfect infinite field, there are a proper smooth integral curve $C$ over $k$ and an open immersion $X\to C$ over $k$ whose closed complement is finite over $k$ (`exists_finite_boundary_compactification`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 43.6 (tag 0BXW): a reduced separated scheme of finite type of dimension $\le1$ has a projective compactification with finitely many boundary points, whose local rings are discrete valuation rings, p. 92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_c0.Def_WeilConjectures_CurveTrace_LccCurveExtension
import Definitions.hex_76.hex_52.Def_WeilConjectures_CurveTrace_LccCurveOpenModel
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Theorems.hex_ca.hex_c1.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_finite_closed_complement
import Definitions.hex_b7.hex_83.Def_WeilConjectures_CurveTrace_LccCurveOpenModelHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Smooth curves have smooth compactifications with finite boundary -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]

variable [PerfectField k] [Infinite k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsSeparated c]

theorem exists_finite_boundary_compactification :
    ∃ (C : Scheme.{0}) (d : C ⟶ Spec (CommRingCat.of k)) (j : X ⟶ C),
      IsIntegral C ∧ IsProper d ∧ SmoothOfRelativeDimension 1 d ∧ IsOpenImmersion j ∧
      j ≫ d = c ∧ ∃ (Z : Scheme.{0}) (i : Z ⟶ C), IsClosedImmersion i ∧
        Set.range i = (Set.range j)ᶜ ∧ IsFinite (i ≫ d) := by
  letI : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
  obtain ⟨M, j, hj, hfac, -⟩ := exists_proper_model_open c
  have : IsOpenImmersion j := hj
  obtain ⟨Z, i, hi, hr, hf⟩ := WeilConjectures.CurveTrace.CurveExtension.exists_finite_closed_complement M.toBase j.opensRange
    ⟨⟨j (Classical.choice (inferInstance : Nonempty X)), Set.mem_range_self _⟩⟩
  exact ⟨M.C, M.toBase, j, inferInstance, inferInstance, inferInstance, hj, hfac,
    Z, i, hi, hr, hf⟩

end WeilConjectures.CurveTrace.CurveExtension


