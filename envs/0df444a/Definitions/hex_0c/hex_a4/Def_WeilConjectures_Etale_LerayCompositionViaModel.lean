-- Prove2me | Definitions.hex_0c.hex_a4.Def_WeilConjectures_Etale_LerayCompositionViaModel
-- name    : WeilConjectures_Etale_LerayCompositionViaModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:26:11.437136+00:00
-- url     : https://prove2.me/theorems/0ca42264-b4d4-59ae-a464-44026f77e135
-- title:
--   Two transport lemmas for the Leray composition
-- statement:
--   * If $u=v$ are open immersions, then $R(u,p)_!=R(v,p)_!$.\n* For a compactification graph $G$ of models $(j,p)$, $(k,q)$ of $f$, the lift $X\to T\times_QY$ of $(u,f)$ is an open immersion.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_67.Def_WeilConjectures_Etale_LerayThroughOpenIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two transport lemmas for the Leray composition -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayCompactificationGraph)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Equal open immersions give equal functors `R(u, p)_!`. -/
theorem lerayShriekAb_congr' {X T S : Scheme.{0}} {u v : X ⟶ T}
    [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v) (p : T ⟶ S) :
    lerayShriekAb u p = lerayShriekAb v p := by
  subst v
  rfl

/-- The lift of `(G.u, f)` to the fibre product `T ×_Q Y` of a compactification graph is an open immersion. -/
theorem isOpenImmersion_graphLift {K : Type} [Field K] {X Y P Q S : Scheme.{0}}
    {w : S ⟶ Spec (.of K)} {j : X ⟶ P} {p : P ⟶ S} {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S}
    {f : X ⟶ Y} (G : LerayCompactificationGraph w j p k q f) :
    IsOpenImmersion (pullback.lift G.u f G.right) := by
  have : IsOpenImmersion (pullback.lift G.u f G.right ≫ pullback.fst G.b k) := by
    rw [pullback.lift_fst]; infer_instance
  exact IsOpenImmersion.of_comp _ (pullback.fst G.b k)

end WeilConjectures.Etale


