-- Prove2me | Definitions.hex_5c.hex_3d.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBoundsHeavy2
-- name    : WeilConjectures_CurveTrace_PerfectOpenConstructibleBoundsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:25.220053+00:00
-- url     : https://prove2.me/theorems/5c3d5888-a607-58a6-9ae4-9911122719e1
-- title:
--   Compactly supported cohomology of a constructible sheaf on an open of a curve vanishes above two
-- statement:
--   For a proper smooth curve over an algebraically closed field, an open $U$ and a constructible torsion $L$ on $U$ killed by $n$ invertible, $H^q(X,U_!L)=0$ for $q>2$ (`open_constructible_Hc_vanishing`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC): for a torsion sheaf on a separated finite type scheme of dimension $\le1$ over an algebraically closed field, $H^q=0$ for $q>2$ and $H^q$ is finite for constructible coefficients prime to the characteristic, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_4a.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBoundsHeavy1
import Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology of a constructible sheaf on an open of a curve vanishes above two -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] (U : X.Opens)

variable {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

include c in

theorem open_constructible_Hc_vanishing (L : SmallEtaleAbelianSheaf U.toScheme)
    (hL : IsConstructibleTorsion L) (n : ℕ) (hn : (n : k) ≠ 0)
    (hnL : n • 𝟙 L = 0) (q : ℕ) (hq : 2 < q) :
    Subsingleton (((shriek U.ι).obj L).H q) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have hnS : n • 𝟙 ((shriek U.ι).obj L) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hnL, Functor.map_zero]
  exact subsingleton_H_of_properCurve c n hn _ (lcc_generic_shriek_constructible U L hL) hnS m

end WeilConjectures.CurveTrace


