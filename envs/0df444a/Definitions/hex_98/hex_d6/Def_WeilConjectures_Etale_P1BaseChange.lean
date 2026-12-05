-- Prove2me | Definitions.hex_98.hex_d6.Def_WeilConjectures_Etale_P1BaseChange
-- name    : WeilConjectures_Etale_P1BaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:19.788296+00:00
-- url     : https://prove2.me/theorems/98d6cb89-7965-571d-beaf-c8cd15755e4b
-- title:
--   A vanishing hypothesis on the closed fibre of the projective line
-- statement:
--   For a ring $A$ and an ideal $I$, `ClosedFibreVanishing A I` says: for every injective sheaf $J$ on $\mathbb P^1_A$, every $n\ne0$ and every $q$, $H^{q+1}(\mathbb P^1_{A/I},i^{*}J[n])=0$, where $J[n]$ is the $n$-torsion of $J$ and $i:\mathbb P^1_{A/I}\to\mathbb P^1_A$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H): the projective line over a henselian local ring, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_84.Def_WeilConjectures_Etale_LambdaInjKill
import Definitions.hex_2a.hex_99.Def_WeilConjectures_Etale_ProperBaseChangeP1Embedding

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A vanishing hypothesis on the closed fibre of the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable (A : Type u) [CommRing A] (I : Ideal A)

/-- Higher cohomology on the closed fibre of torsion in injective sheaves on the projective line vanishes. -/
def ClosedFibreVanishing : Prop :=
  ∀ (J : SmallEtaleAbelianSheaf (P1 A)), Injective J → ∀ (n : ℕ), n ≠ 0 → ∀ q : ℕ,
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (P1 (A ⧸ I))) (topEtale _))
      ((smallEtalePullback (iP1 I)).obj (tors J n)) (q + 1))

variable {A I}

end WeilConjectures.Etale.P1BaseChange


