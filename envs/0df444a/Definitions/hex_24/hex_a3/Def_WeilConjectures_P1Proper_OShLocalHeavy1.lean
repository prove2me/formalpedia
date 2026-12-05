-- Prove2me | Definitions.hex_24.hex_a3.Def_WeilConjectures_P1Proper_OShLocalHeavy1
-- name    : WeilConjectures_P1Proper_OShLocalHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:59.35558+00:00
-- url     : https://prove2.me/theorems/24a39b7f-643d-5763-a84d-8858eca0cc19
-- title:
--   The strict henselization of a locally noetherian scheme is noetherian
-- statement:
--   If $\bar s$ factors through an affine open with noetherian ring of sections, or $S$ is locally noetherian, then $O^{sh}_{\bar s}$ is noetherian.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.Etale.HenselNoeth.isNoetherianRing_OSh` (imported as a statement).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 46.3 (tag 06LJ), p. 114. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS) and Lemma 33.1 (tag 04HX), p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_af.hex_9f.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_OSh
import Definitions.hex_d1.hex_f9.Def_WeilConjectures_P1Proper_OShLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The strict henselization of a locally noetherian scheme is noetherian -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.P1Proper.OShLocal

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Etale

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [AlgebraicGeometry.Etale g] {Ω : Type u} [Field Ω]
  [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

end Etale

section Open

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
  (U : S.Opens) (hs : Set.range s.base ⊆ U)

variable {U} (hU : IsAffineOpen U)

end Open

section Noetherian

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

theorem isNoetherianRing_OSh_of_affineOpen {U : S.Opens} (hU : IsAffineOpen U)
    (hs : Set.range s.base ⊆ U) [IsNoetherianRing Γ(S, U)] : IsNoetherianRing (OSh s) := by
  have := WeilConjectures.Etale.HenselNoeth.isNoetherianRing_OSh (A := Γ(S, U)) (sAffine s hs hU)
  exact isNoetherianRing_of_ringEquiv _
    (oshIsoAffineOpen s hs hU).symm.commRingCatIsoToRingEquiv

theorem isNoetherianRing_OSh_of_isLocallyNoetherian [IsLocallyNoetherian S] :
    IsNoetherianRing (OSh s) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (s.base default)) isOpen_univ
  have hs : Set.range s.base ⊆ U := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a default]
    exact hxU
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact isNoetherianRing_OSh_of_affineOpen s hU hs

end Noetherian

end WeilConjectures.P1Proper.OShLocal


