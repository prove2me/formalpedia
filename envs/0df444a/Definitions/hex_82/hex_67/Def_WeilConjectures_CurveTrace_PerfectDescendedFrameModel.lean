-- Prove2me | Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
-- name    : WeilConjectures_CurveTrace_PerfectDescendedFrameModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:29:34.806428+00:00
-- url     : https://prove2.me/theorems/8267fbca-aede-5181-8096-793a41fb4902
-- title:
--   The descended regular complex of a frame cover
-- statement:
--   `descendedRegularComplex c U R n`: the group complex, over $X_{\bar k}$, of the coefficient sheaf $U_!(\pi_*\mathbb Z/n)$ of a finite frame cover with its $\operatorname{Aut}M$-action.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_71.Def_WeilConjectures_CurveTrace_PerfectActionCurveModel
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_c9.hex_ba.Def_WeilConjectures_CurveTrace_PerfectPullbackGroupFibres
import Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The descended regular complex of a frame cover -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

/-- The group complex of the coefficient sheaf of a frame cover over the algebraic closure. -/
abbrev descendedRegularComplex :=
  descendedGroupComplex c (coefficients U R n) n (killed U R n) (action U R n)

variable (p : ℕ) [Fact p.Prime] [CharP k p]

end WeilConjectures.CurveTrace.FrameShriek


