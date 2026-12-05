-- Prove2me | Definitions.hex_bd.hex_f2.Def_WeilConjectures_Etale_ShriekPlusHomologyIsoHeavy
-- name    : WeilConjectures_Etale_ShriekPlusHomologyIsoHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:04:25.659708+00:00
-- url     : https://prove2.me/theorems/bdf213ae-006b-5c1d-8f03-acae048cbe2c
-- title:
--   $H^q(k_!L)\cong k_!H^q(L)$ for étale $k$
-- statement:
--   Let $k:U\to X$ be étale. Since $k_!$ is exact, it is applied termwise to $D^+(U_{\mathrm{et}})$, and `shriekPlusHomologyIso k q` is the natural isomorphism $H^q(k_!L)\cong k_!H^q(L)$ of abelian sheaves on $X$, for $L\in D^+(U_{\mathrm{et}})$.
--
--   **Formalization Note.** Companion file: the exactness of $k_!$ is a separately published result imported as a statement.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, Scholie 5.1.3 and its discussion, PDF p. 221. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_20.Def_WeilConjectures_Etale_RfShriekAbsolute
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Theorems.hex_78.hex_aa.Thm_WeilConjectures_Etale_shriek_preserves_all_colimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^q(k_!L)\cong k_!H^q(L)$ for étale $k$ -/

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

/-- For étale `k`, the cohomology sheaves of `k_! L` are `k_!` of those of `L`. -/
def WeilConjectures.Etale.shriekPlusHomologyIso
    {U X : Scheme.{u}} (k : U ⟶ X) [Etale k]
    [HasDerivedCategory.{v} (SmallEtaleAbelianSheaf U)]
    [HasDerivedCategory.{v} (SmallEtaleAbelianSheaf X)] (q : ℤ) :
    letI exactShriek : PreservesFiniteLimits (shriek k) :=
      preservesFiniteLimits_of_natIso ((shriekShAdj k).leftAdjointUniq (shriekAdj k))
    pullPlus (shriek k) ⋙ DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf X) q ≅
      DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf U) q ⋙ shriek k := by
  letI exactShriek : PreservesFiniteLimits (shriek k) :=
    WeilConjectures.Etale.RfShriek.preservesFiniteLimits_shriek k
  letI shriekColimits : PreservesColimits (shriek k) :=
    WeilConjectures.Etale.shriek_preserves_all_colimits k
  exact WeilConjectures.PoincareDuality.TraceFK.exactPlusHomologyNatIso (shriek k) q


