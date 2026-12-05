-- Prove2me | Definitions.hex_25.hex_4a.Def_WeilConjectures_ArtinApprox_AlgPSHeavy2
-- name    : WeilConjectures_ArtinApprox_AlgPSHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:32.132987+00:00
-- url     : https://prove2.me/theorems/254a7f34-931a-53ff-bdb1-a2a9f1ff757c
-- title:
--   $K\langle x\rangle$ is noetherian
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file registers the instance: $K\langle x\rangle$ is noetherian.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization` (imported as a statement).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 46.3 (tag 06LJ), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $K\langle x\rangle$ is noetherian -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section AlgPS

variable (K : Type u) [Field K] (n : ℕ)

/-- `K⟨x⟩` is noetherian. Registered as an instance. -/
instance isNoetherianRing_algPS : IsNoetherianRing (AlgPS K n) :=
  WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization _

end AlgPS

end WeilConjectures.ArtinApprox


