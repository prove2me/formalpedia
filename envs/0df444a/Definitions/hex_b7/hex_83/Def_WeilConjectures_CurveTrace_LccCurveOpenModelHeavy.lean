-- Prove2me | Definitions.hex_b7.hex_83.Def_WeilConjectures_CurveTrace_LccCurveOpenModelHeavy
-- name    : WeilConjectures_CurveTrace_LccCurveOpenModelHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:09.337969+00:00
-- url     : https://prove2.me/theorems/b7836579-0b8e-46b1-8cba-0a245d6b1d7b
-- title:
--   A separated smooth curve is open in the proper model of its function field
-- statement:
--   Over a perfect infinite field, a separated smooth integral curve $X$ embeds as an open subscheme of the proper curve model of $k(X)$, compatibly with function fields (`exists_proper_model_open`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 43.6 (tag 0BXW): a reduced separated scheme of finite type of dimension $\le1$ has a projective compactification with finitely many boundary points, whose local rings are discrete valuation rings, p. 92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_76.hex_38.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_proper_model_map
import Definitions.hex_76.hex_52.Def_WeilConjectures_CurveTrace_LccCurveOpenModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A separated smooth curve is open in the proper model of its function field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (d : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 d]
  (f : X ⟶ Y) (e : Y.functionField ≃+* X.functionField)
  (he : genericMap X ≫ f = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ genericMap Y)

end WeilConjectures.CurveTrace.CurveExtension

namespace WeilConjectures.CurveTrace.CurveExtension

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [PerfectField k] [Infinite k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsSeparated c]

theorem exists_proper_model_open :
    letI : Algebra k X.functionField := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∃ (M : AlgebraicCurve.CurveModel k X.functionField) (j : X ⟶ M.C),
      IsOpenImmersion j ∧ j ≫ M.toBase = c ∧ genericMap X ≫ j =
        Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫ genericMap M.C := by
  letI : Algebra k X.functionField := (AlgebraicCurve.baseToFunctionField c).toAlgebra
  obtain ⟨M, j, hj, hgen⟩ := exists_proper_model_map c
  exact ⟨M, j, comparison_isOpenImmersion c M.toBase j M.ffEquiv.symm hgen hj, hj, hgen⟩

end WeilConjectures.CurveTrace.CurveExtension


