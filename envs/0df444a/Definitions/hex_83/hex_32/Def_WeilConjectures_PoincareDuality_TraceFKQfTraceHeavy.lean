-- Prove2me | Definitions.hex_83.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:33:19.866895+00:00
-- url     : https://prove2.me/theorems/8332a142-f609-5a6d-9687-361040faed61
-- title:
--   The trace of a finite model of a quasi-finite flat morphism
-- statement:
--   Here a `Model f` of $f:X\to S$ is a factorization $X\xrightarrow{j}P\xrightarrow{p}S$ with $j$ an open immersion and $p$ proper, and `higher c m` $=R^mp_*\circ j_!$. For $f$ flat of finite presentation with a finite model, `qfTrace c` $:R^0p_*j_!f^*\to\mathrm{id}$ is the trace.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace of a finite model of a quasi-finite flat morphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.Etale.TraceFlat

attribute [instance] Model.open_j Model.proper_p

/-- The trace `R⁰p_* j_! f^* ⟶ id` of a finite model of a quasi-finite flat morphism. -/
def qfTrace {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] :
    smallEtalePullback f ⋙ higher c 0 ⟶ 𝟭 _ := by
  haveI : Flat (c.j ≫ c.p) := c.fac.symm ▸ inferInstanceAs (Flat f)
  haveI : LocallyOfFinitePresentation (c.j ≫ c.p) :=
    c.fac.symm ▸ inferInstanceAs (LocallyOfFinitePresentation f)
  exact (Functor.whiskerRight (eqToHom (congrArg (fun m : X ⟶ Y ↦ smallEtalePullback m)
      c.fac.symm)) (higher c 0)) ≫
    (Functor.whiskerLeft (smallEtalePullback (c.j ≫ c.p))
      (Functor.whiskerLeft (shriek c.j) (higherDirectImageZeroIso c.p).hom)) ≫
    (Functor.associator _ _ _).inv ≫ supportedTrace c.j c.p

end WeilConjectures.PoincareDuality.TraceFK


