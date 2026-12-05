-- Prove2me | Definitions.hex_6d.hex_cb.Def_WeilConjectures_Etale_O4e8shEqHeavy2
-- name    : WeilConjectures_Etale_O4e8shEqHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T22:04:25.900741+00:00
-- url     : https://prove2.me/theorems/6dcbbba5-9df8-5352-bb27-859232af6293
-- title:
--   The transfer of a finite flat endomorphism on $H^{2d}(X,\Lambda_\nu)$
-- statement:
--   For a prime $\ell$, a scheme $X$, a finite flat morphism $f:X\to X$ of finite presentation and integers $d,\nu$, `o4e8φ ℓ X f d ν` is the endomorphism of the abelian group $H^{2d}(X,\Lambda_\nu)$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, given by the transfer `transferH f` attached to the trace of the finite flat morphism $f$.
--
--   **Formalization Note.** This bundle holds only this map; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264 (trace of a finite flat morphism); Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.55.2 (tag 03QP), p. 83 (cohomology along a finite morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6c.hex_fe.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy1
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_9e.hex_f2.Def_WeilConjectures_Etale_O4e8shEq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The transfer of a finite flat endomorphism on $H^{2d}(X,\Lambda_\nu)$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim

open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The transfer `transferH f`, as an endomorphism of `H^{2d}(X, Λ_ν)` in `Ab`. -/
noncomputable def o4e8φ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (f : X ⟶ X) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] (d ν : ℕ) :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj (const X (Lam.{0} ℓ ν)) ⟶
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj (const X (Lam.{0} ℓ ν)) :=
  AddCommGrpCat.ofHom (transferH f (finiteFlatTrace f) (Lam.{0} ℓ ν) (2 * d))

end WeilConjectures.Etale


