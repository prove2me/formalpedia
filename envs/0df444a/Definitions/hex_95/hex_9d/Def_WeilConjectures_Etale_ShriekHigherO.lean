-- Prove2me | Definitions.hex_95.hex_9d.Def_WeilConjectures_Etale_ShriekHigherO
-- name    : WeilConjectures_Etale_ShriekHigherO
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:30:39.377272+00:00
-- url     : https://prove2.me/theorems/959dc0d1-f05c-585f-bbcd-aa13b08b0f0b
-- title:
--   $H^n$ of $R(j,p)_!$ on single complexes, as an irreducible definition
-- statement:
--   For an open immersion $j:X\to P$, $p:P\to S$ and $n$, `shriekHigherO j p n` is the isomorphism $H^n\circ R(j,p)_!\circ(\,\cdot\,)[0]\cong R^n(j,p)_!$ between the derived and the sheaf-level higher direct images with compact support.\n\n**Formalization Note.** It is declared with `irreducible_def` (equal to `shriekHigherNatIso j p n`) so that it does not unfold during elaboration.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_e6.Def_WeilConjectures_Etale_LerayShriekLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^n$ of $R(j,p)_!$ on single complexes, as an irreducible definition -/

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality.TraceFK (shriekHigherNatIso derivedShriekHigher)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The isomorphism `H^n ∘ R(j, p)_! ∘ (·)[0] ≅ R^n(j, p)_!`, declared irreducible (equal to `shriekHigherNatIso j p n`). -/
irreducible_def shriekHigherO {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n : ℕ) :
    derivedShriekHigher j p (n : ℤ) ≅ RfShriek.higher j p n :=
  shriekHigherNatIso j p n

end WeilConjectures.Etale


