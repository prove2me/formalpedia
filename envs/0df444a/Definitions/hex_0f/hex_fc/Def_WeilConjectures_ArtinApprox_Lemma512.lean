-- Prove2me | Definitions.hex_0f.hex_fc.Def_WeilConjectures_ArtinApprox_Lemma512
-- name    : WeilConjectures_ArtinApprox_Lemma512
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:26.549866+00:00
-- url     : https://prove2.me/theorems/0ffcfe93-1e5f-5f3f-b7b1-80311923e1d1
-- title:
--   Evaluation in a subalgebra of $K[[x]]$
-- statement:
--   For a $K$-subalgebra $R\subseteq K[[x]]$ containing the $x_i$, evaluating a polynomial at $(x,z)$ with $z\in R^m$ inside $R$ and then viewing the result in $K[[x]]$ is evaluation in $K[[x]]$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Evaluation in a subalgebra of $K[[x]]$ -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K]

local notation "𝕏" => MvPowerSeries.X

theorem coe_aeval_sumElim {N m : ℕ} {R : Subalgebra K (MvPowerSeries (Fin N) K)}
    (hX : ∀ i, (𝕏 i : MvPowerSeries (Fin N) K) ∈ R) (z : Fin m → R)
    (p : MvPolynomial (Fin N ⊕ Fin m) K) :
    ((MvPolynomial.aeval (Sum.elim (fun i ↦ (⟨𝕏 i, hX i⟩ : R)) z) p : R) :
        MvPowerSeries (Fin N) K) =
      MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (z j : MvPowerSeries (Fin N) K)) p := by
  change R.val _ = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext v
  cases v <;> rfl

end WeilConjectures.ArtinApprox.Lemma512


