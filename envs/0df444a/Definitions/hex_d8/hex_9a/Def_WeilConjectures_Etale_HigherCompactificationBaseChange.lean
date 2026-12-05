-- Prove2me | Definitions.hex_d8.hex_9a.Def_WeilConjectures_Etale_HigherCompactificationBaseChange
-- name    : WeilConjectures_Etale_HigherCompactificationBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:31:41.038378+00:00
-- url     : https://prove2.me/theorems/d89a1bd4-df63-53d2-82da-198dfb1a8b1d
-- title:
--   The base change map for $R^qp_*j_!$ along a cartesian square
-- statement:
--   Let $j:U\to P$ be an open immersion, $p:P\to S$ proper, and a cartesian square with $g:S'\to S$, $g':P'\to P$ and $p':P'\to S'$. For an abelian sheaf $F$ on $U$ and $q\in\mathbb N$, `higherCompactificationBaseChange` is the base change map $$g^*R^qp_*(j_!F)\longrightarrow R^qp'_*\big(g'^*j_!F\big).$$ The file defines the map; that it is an isomorphism (proper base change) is a separate statement.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), base change theorem for direct images with proper support, p. 91 (PDF p. 107). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.2.6, PDF p. 231. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The base change map for $R^qp_*j_!$ along a cartesian square -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

/-- The base change map `g^* R^q p_* (j_! F) ⟶ R^q p'_* (g'^* j_! F)` for a cartesian square. -/
def WeilConjectures.Etale.higherCompactificationBaseChange
    {U P S Pprime Sprime : Scheme.{u}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (g : Sprime ⟶ S) (gprime : Pprime ⟶ P) (pprime : Pprime ⟶ Sprime)
    (h : IsPullback gprime pprime p g) (q : ℕ)
    (F : SmallEtaleAbelianSheaf U) :
    (smallEtalePullback g).obj ((RfShriek.higher j p q).obj F) ⟶
      (higherDirectImage pprime q).obj
        ((smallEtalePullback gprime).obj ((shriek j).obj F)) := by
  exact higherDirectImageBaseChange h q ((shriek j).obj F)


