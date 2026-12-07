-- Prove2me | Definitions.hex_2d.hex_81.Def_WeilConjectures_CurveTrace_PerfectFrameCanonicalFibresHeavy
-- name    : WeilConjectures_CurveTrace_PerfectFrameCanonicalFibresHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:13:57.373355+00:00
-- url     : https://prove2.me/theorems/2d811e45-b455-59d1-a61b-6d7c5600939d
-- title:
--   Stalks of the regular coefficient sheaf are injective group-ring modules
-- statement:
--   Let $R$ be a finite frame cover of an abelian sheaf $L$ on $X_{ét}$ with finite coefficients $M$ (a finite étale surjective $P\to X$ with a trivialization $L|_P\cong\underline M$), and $\operatorname{Aut}M$ acting on $P$ by deck transformations. For $n\ne0$, the stalk of the regular sheaf $\pi_*\underline{\mathbb Z/n}$ of $\pi:P\to X$ with its $\operatorname{Aut}M$-action at every geometric point is an injective $\mathbb Z/n[\operatorname{Aut}M]$-module (`injective_fibre`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModulesHeavy
import Definitions.hex_a3.hex_be.Def_WeilConjectures_CurveTrace_PerfectFrameCanonicalFibres

attribute [local instance] WeilConjectures.CurveTrace.FrameCanonical.fibre_additive

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of the regular coefficient sheaf are injective group-ring modules -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.FrameCanonical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (n : ℕ)

variable [NeZero n]

theorem injective_fibre : Injective (moduleObject R s n) :=
  Injective.of_iso (closureIso R s n).symm
    (FrameFibreModule.injective_fibre R (closureMap (Ω := Ω) ≫ s) n)

end WeilConjectures.CurveTrace.FrameCanonical


