-- Prove2me | Definitions.hex_d5.hex_f9.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy2
-- name    : WeilConjectures_Etale_FinitePushforwardStalkHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:23.02415+00:00
-- url     : https://prove2.me/theorems/d5f91acc-5ea9-55cc-953d-95bf74a2bebc
-- title:
--   The stalk of a finite pushforward is the product of the stalks over the fibre
-- statement:
--   For a finite morphism $f:Y\to X$ (universe $u$), a geometric point $s$ of $X$ with values in an algebraically closed field and an abelian sheaf $G$ on $Y_{ét}$, `stalkEquiv` is the additive isomorphism
--   $$(f_*G)_s\;\cong\;\prod_{t\in f^{-1}(s)}G_t,$$
--   given by the stalk map (bijective by `stalkHom_injective` and `stalkHom_surjective`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_47.hex_46.Thm_WeilConjectures_Etale_stalkHom_injective
import Theorems.hex_5b.hex_e3.Thm_WeilConjectures_Etale_stalkHom_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk of a finite pushforward is the product of the stalks over the fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

variable {f s}

variable [IsFinite f] [IsAlgClosed Ω]

/-- The isomorphism between the stalk of `f_* G` at `s` and the product of the stalks of `G` over the fibre. -/
def stalkEquiv (G : SmallEtaleAbelianSheaf Y) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((smallEtalePushforward f).obj G)) ≃+
      ∀ t : FibPt f s, ToType ((Scheme.pointSmallEtale t.1).sheafFiber.obj G) :=
  AddEquiv.ofBijective (stalkHom f s G) ⟨stalkHom_injective G, stalkHom_surjective G⟩

end WeilConjectures.Etale


