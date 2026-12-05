-- Prove2me | Definitions.hex_21.hex_d6.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy2
-- name    : WeilConjectures_Etale_ShriekFiniteEtaleHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:50.197512+00:00
-- url     : https://prove2.me/theorems/21d6b83e-fac2-5fe1-a6d0-638d18b3c4fb
-- title:
--   Extension by zero equals pushforward along a finite étale morphism
-- statement:
--   For $\pi:Y\to X$ finite étale, $\pi_*$ is left adjoint to $\pi^{*}$ with unit `psi` and counit the trace (`pushforwardRestrAdj`); consequently $\pi_!\to\pi_*$ is an isomorphism (`isIso_theta`, `shriekIsoPushforward`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.7 (tag 03S7): $j_!\to j_*$ is an isomorphism for $j$ finite étale, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_98.hex_e5.Thm_WeilConjectures_Etale_ShriekFin_psi_restr_trace
import Theorems.hex_78.hex_44.Thm_WeilConjectures_Etale_ShriekFin_psi_trace
import Definitions.hex_ea.hex_39.Def_WeilConjectures_Etale_ShriekFiniteEtaleAuxHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero equals pushforward along a finite étale morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ShriekFin

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Theta

variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

/-- For finite étale `π`, pushforward is left adjoint to restriction. -/
def pushforwardRestrAdj : smallEtalePushforward π ⊣ restr π :=
  Adjunction.mkOfUnitCounit
    { unit := psi π
      counit := traceNat π
      left_triangle := NatTrans.ext <| funext fun F ↦ by
        simpa [traceNat_app] using WeilConjectures.Etale.ShriekFin.psi_trace π F
      right_triangle := NatTrans.ext <| funext fun G ↦ by
        simpa [traceNat_app] using WeilConjectures.Etale.ShriekFin.psi_restr_trace π G }

theorem isIso_theta : IsIso (theta π) := by
  have key : theta π = ((shriekAdj π).leftAdjointUniq (pushforwardRestrAdj π)).hom := by
    apply NatTrans.ext
    funext F
    apply ((shriekAdj π).homEquiv _ _).injective
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
    exact ((shriekAdj π).homEquiv _ _).apply_symm_apply ((psi π).app F)
  rw [key]
  infer_instance

/-- `π_! ≅ π_*` for a finite étale morphism `π`. -/
def shriekIsoPushforward : shriek π ≅ smallEtalePushforward π :=
  haveI := isIso_theta π
  asIso (theta π)

end Theta

end WeilConjectures.Etale.ShriekFin


