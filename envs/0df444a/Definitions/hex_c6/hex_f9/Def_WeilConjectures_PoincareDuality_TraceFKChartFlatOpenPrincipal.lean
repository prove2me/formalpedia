-- Prove2me | Definitions.hex_c6.hex_f9.Def_WeilConjectures_PoincareDuality_TraceFKChartFlatOpenPrincipal
-- name    : WeilConjectures_PoincareDuality_TraceFKChartFlatOpenPrincipal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:40:00.952045+00:00
-- url     : https://prove2.me/theorems/c6f91457-fd3e-53ea-956f-6f05bec66ac1
-- title:
--   A flat localization extends to a principal open neighbourhood
-- statement:
--   Let $A$ be noetherian and $B$ a finite type $A$-algebra. If $B_{\mathfrak q}$ is flat over $A$ for a prime $\mathfrak q$, there is $s\notin\mathfrak q$ such that $B_{\mathfrak Q}$ is flat over $A$ for every prime $\mathfrak Q$ with $s\notin\mathfrak Q$ (openness of the flat locus, a public platform statement).
-- source:
--   Auxiliary material of this formalization (commutative algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Definitions.hex_96.hex_12.Def_WeilConjectures_P1Proper_FlatnessModuloPowers
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A flat localization extends to a principal open neighbourhood -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK

universe u

theorem chartFlatOpen_exists_principal
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Algebra.FiniteType A B]
    (q : PrimeSpectrum B) (hq : Module.Flat A (Localization.AtPrime q.asIdeal)) :
    ∃ s : B, s ∉ q.asIdeal ∧
      ∀ Q : PrimeSpectrum B, s ∉ Q.asIdeal →
        Module.Flat A (Localization.AtPrime Q.asIdeal) := by
  have hO : IsOpen {Q : PrimeSpectrum B |
      Module.Flat A (Localization.AtPrime Q.asIdeal)} :=
    Module.Flat.isOpen_setOf_flat_localization_atPrime
  obtain ⟨_, ⟨s, rfl⟩, hqs, hs⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hO q hq
  refine ⟨s, hqs, ?_⟩
  intro Q hQ
  exact hs hQ

end WeilConjectures.PoincareDuality.TraceFK


