-- Prove2me | Definitions.hex_9a.hex_51.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameConditionsHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectDescendedFrameConditionsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:28:03.147383+00:00
-- url     : https://prove2.me/theorems/9a51faf4-cb5c-5281-a1ff-cfd9e013598f
-- title:
--   Stalks of the regular coefficient sheaf are injective group-ring modules
-- statement:
--   For a finite frame cover $R$ over an open $U\subseteq X$ with coefficients $M$, the coefficient sheaf $U_!(\pi_*\mathbb Z/n)$ with its $\operatorname{Aut}M$-action, pulled back along any $f:Y\to X$, has stalks that are injective $\mathbb Z/n[\operatorname{Aut}M]$-modules (`injective_pullback_fibre`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c9.hex_ba.Def_WeilConjectures_CurveTrace_PerfectPullbackGroupFibres
import Definitions.hex_e6.hex_21.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibresHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of the regular coefficient sheaf are injective group-ring modules -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (U : X.Opens) {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M) (n : ℕ) [NeZero n]

variable {Y : Scheme.{0}} (f : Y ⟶ X)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)

attribute [local instance] fibre_additive

theorem injective_pullback_fibre :
    Injective (TorsionActions.throughModule (sf (Scheme.pointSmallEtale s)) n
      ((smallEtalePullback f).obj (coefficients U R n))
      (TorsionActions.mapKilled (smallEtalePullback f) n (coefficients U R n) (killed U R n))
      (TorsionActions.mappedAction (smallEtalePullback f) (coefficients U R n) (action U R n))) :=
  Injective.of_iso (groupFibrePullbackIso f s (coefficients U R n) n (killed U R n) (action U R n))
    (injective_fibre U R n (s ≫ f))

end WeilConjectures.CurveTrace.FrameShriek


