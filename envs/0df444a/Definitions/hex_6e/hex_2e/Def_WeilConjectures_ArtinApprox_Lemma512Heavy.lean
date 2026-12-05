-- Prove2me | Definitions.hex_6e.hex_2e.Def_WeilConjectures_ArtinApprox_Lemma512Heavy
-- name    : WeilConjectures_ArtinApprox_Lemma512Heavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:42.448887+00:00
-- url     : https://prove2.me/theorems/6e2e975a-13ca-514f-9992-bd8da9a9fcb2
-- title:
--   Polynomials lie in subalgebras of $K[[x]]$ containing the variables
-- statement:
--   For a $K$-subalgebra $R\subseteq K[[x]]$ containing the $x_i$, every polynomial in $x$ lies in $R$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.polynomials_le_of_forall_X_mem` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_02.hex_21.Thm_WeilConjectures_ArtinApprox_polynomials_le_of_forall_X_mem
import Definitions.hex_0f.hex_fc.Def_WeilConjectures_ArtinApprox_Lemma512

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Polynomials lie in subalgebras of $K[[x]]$ containing the variables -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K]

local notation "𝕏" => MvPowerSeries.X

theorem coe_mem_of_forall_X_mem {N : ℕ} {R : Subalgebra K (MvPowerSeries (Fin N) K)}
    (hX : ∀ i, (𝕏 i : MvPowerSeries (Fin N) K) ∈ R) (p : MvPolynomial (Fin N) K) :
    (p : MvPowerSeries (Fin N) K) ∈ R :=
  polynomials_le_of_forall_X_mem hX ⟨p, by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.coeToMvPowerSeries.algHom_apply,
      Algebra.algebraMap_self, MvPowerSeries.map_id]
    rfl⟩

end WeilConjectures.ArtinApprox.Lemma512


