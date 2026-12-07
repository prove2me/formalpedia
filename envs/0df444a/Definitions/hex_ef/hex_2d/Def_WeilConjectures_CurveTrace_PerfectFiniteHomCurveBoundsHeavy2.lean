-- Prove2me | Definitions.hex_ef.hex_2d.Def_WeilConjectures_CurveTrace_PerfectFiniteHomCurveBoundsHeavy2
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomCurveBoundsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:13:56.013323+00:00
-- url     : https://prove2.me/theorems/ef2d717d-f846-5793-8490-e53ec9c7df86
-- title:
--   Equivariant homomorphism sheaves on a curve: finite cohomology
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed. In the same setting every $H^q$ is finite (`finite_curve_cohomology`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC): for a torsion sheaf on a separated finite type scheme of dimension $\le1$ over an algebraically closed field, $H^q=0$ for $q>2$ and $H^q$ is finite for constructible coefficients prime to the characteristic, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_7d.Def_WeilConjectures_CurveTrace_PerfectFiniteHomConstructible
import Definitions.hex_78.hex_e0.Def_WeilConjectures_CurveTrace_PerfectFiniteConstructibleHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant homomorphism sheaves on a curve: finite cohomology -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.FiniteHom

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (A : Action (SmallEtaleAbelianSheaf X) G)
  (hA : IsConstructibleTorsion A.V) (n : ℕ) (hn : (n : k) ≠ 0) (hkill : n • 𝟙 A.V = 0)

include c hA hn hkill in
theorem finite_curve_cohomology (q : ℕ) : Finite (((functor σ).obj A).H q) :=
  finite_H_constructible c _ (constructible σ A hA) n hn (killed σ n A hkill) q

end WeilConjectures.CurveTrace.FiniteHom


