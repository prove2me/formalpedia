-- Prove2me | Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap
-- name    : WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:30.560204+00:00
-- url     : https://prove2.me/theorems/e26c4773-0e64-5195-8db4-2472f33dab9d
-- title:
--   The map $(ju)_!\mu_n\to j_!\mu_n$ for an open $U\subset X$
-- statement:
--   For open immersions $u:U\to X$, $j:X\to P$ with $u^*\mu_{n,X}\cong\mu_{n,U}$, `q2OpenSheafMap u j n` is $(ju)_!\mu_n\cong j_!u_!\mu_n$ followed by $j_!$ of $u_!u^*\mu_n\to\mu_n$ (the counit).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.4, p. 307. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map $(ju)_!\mu_n\to j_!\mu_n$ for an open $U\subset X$ -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The map `(u ≫ j)_! μ_n ⟶ j_! μ_n`: composition isomorphism of extensions by zero, then `j_!` of the counit of `u_! ⊣ u^*`. -/
def q2OpenSheafMap {U X P : Scheme.{0}} (u : U ⟶ X) [IsOpenImmersion u]
    (j : X ⟶ P) [IsOpenImmersion j] (n : ℕ)
    [IsIso (muRestriction u n)] :
    (shriek (u ≫ j)).obj (mu U n) ⟶ (shriek j).obj (mu X n) :=
  (shriekCompIso u j).hom.app (mu U n) ≫
    (shriek j).map ((shriek u).map
      ((asIso (muRestriction u n)).inv ≫
        ((restrIsoPullback u).app (mu X n)).inv) ≫
      (shriekAdj u).counit.app (mu X n))

end WeilConjectures.CurveTrace.Nonreduced


