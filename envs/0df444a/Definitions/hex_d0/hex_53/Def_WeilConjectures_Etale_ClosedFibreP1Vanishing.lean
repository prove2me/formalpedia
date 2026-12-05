-- Prove2me | Definitions.hex_d0.hex_53.Def_WeilConjectures_Etale_ClosedFibreP1Vanishing
-- name    : WeilConjectures_Etale_ClosedFibreP1Vanishing
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:23.27493+00:00
-- url     : https://prove2.me/theorems/d05374eb-97d2-54f9-9e84-cb4c38b11f92
-- title:
--   The degree-one vanishing hypothesis on the closed fibre of $\mathbb P^1$
-- statement:
--   For a noetherian ring $A$, the Laurent ring $A[T,T^{-1}]$ is noetherian (instance). `ClosedFibreVanishingDeg1 A I`: for every injective sheaf $J$ on $\mathbb P^1_A$ and every $n\ne0$, $H^1(\mathbb P^1_{A/I},i^{*}J[n])=0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H): the projective line over a henselian local ring, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2f.hex_ed.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKilling
import Definitions.hex_1c.hex_20.Def_WeilConjectures_Etale_HenselNoethPair
import Definitions.hex_98.hex_d6.Def_WeilConjectures_Etale_P1BaseChange
import Definitions.hex_5d.hex_f7.Def_WeilConjectures_Etale_P1Vanish

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The degree-one vanishing hypothesis on the closed fibre of $\mathbb P^1$ -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.Henselization

/-- The Laurent polynomial ring over a noetherian ring is noetherian. Registered as an instance. -/
instance isNoetherianRing_laurentRing (A : Type u) [CommRing A] [IsNoetherianRing A] :
    IsNoetherianRing (LaurentRing A) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial A)) _
    inferInstance

variable (A : Type u) [CommRing A] (I : Ideal A)

/-- First cohomology on the closed fibre of torsion in injective sheaves on the projective line vanishes. -/
def ClosedFibreVanishingDeg1 : Prop :=
  ∀ (J : SmallEtaleAbelianSheaf (P1 A)), Injective J → ∀ (n : ℕ), n ≠ 0 →
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (P1 (A ⧸ I))) (topEtale _))
      ((smallEtalePullback (iP1 I)).obj (tors J n)) (0 + 1))

variable {A I}

end WeilConjectures.Etale.P1BaseChange


