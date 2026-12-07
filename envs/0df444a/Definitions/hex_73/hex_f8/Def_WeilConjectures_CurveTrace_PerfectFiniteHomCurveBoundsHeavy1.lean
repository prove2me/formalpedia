-- Prove2me | Definitions.hex_73.hex_f8.Def_WeilConjectures_CurveTrace_PerfectFiniteHomCurveBoundsHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomCurveBoundsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:04.599125+00:00
-- url     : https://prove2.me/theorems/73f89e1c-eae5-5f58-9922-9a4b97032d09
-- title:
--   Equivariant homomorphism sheaves on a curve: vanishing above degree two
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed. For the sheaf of $G$-equivariant homomorphisms from $M$ to a constructible torsion $A$ killed by $n$ invertible in $k$, $H^q=0$ for $q>2$ (`curve_cohomology_above_two`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC): for a torsion sheaf on a separated finite type scheme of dimension $\le1$ over an algebraically closed field, $H^q=0$ for $q>2$ and $H^q$ is finite for constructible coefficients prime to the characteristic, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f0.hex_bd.Def_WeilConjectures_CurveTrace_PerfectConstructibleOpen
import Definitions.hex_67.hex_7d.Def_WeilConjectures_CurveTrace_PerfectFiniteHomConstructible
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_53.hex_41.Thm_WeilConjectures_CurveTrace_lcc_constructible_field
import Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant homomorphism sheaves on a curve: vanishing above degree two -/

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
theorem curve_cohomology_above_two (q : ℕ) (hq : 2 < q) :
    Subsingleton (((functor σ).obj A).H q) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  exact subsingleton_H_of_properCurve c n hn _
    (WeilConjectures.CurveTrace.lcc_constructible_field (FiniteFields.Etale.isConstructibleTorsion_pullback (genericMap X) (constructible σ A hA)))
    (killed σ n A hkill) m

end WeilConjectures.CurveTrace.FiniteHom


