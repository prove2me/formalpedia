-- Prove2me | Definitions.hex_4e.hex_65.Def_WeilConjectures_Etale_PadicSystemsComplement
-- name    : WeilConjectures_Etale_PadicSystemsComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:08.674812+00:00
-- url     : https://prove2.me/theorems/4e65e8fb-cd95-5796-9dcf-fcaa9b055caa
-- title:
--   Uniqueness of the ℓ-adic limit of a compatible system
-- statement:
--   A family $a_\nu\in\mathbb Z/\ell^{\nu+1}$ compatible with reductions has at most one $\ell$-adic integer $x$ with $x\equiv a_\nu\bmod\ell^{\nu+1}$ for all $\nu$ (`padicLimit_unique`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_Etale_PadicSystems`, holding declarations of the same source module that the published file lacks.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Uniqueness of the ℓ-adic limit of a compatible system -/

noncomputable section

namespace WeilConjectures.Etale

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

variable {ℓ}

lemma padicLimit_unique (a : ∀ ν : ℕ, ZMod (ℓ ^ (ν + 1))) (ha : ∀ ν, redZ ν (a (ν + 1)) = a ν)
    (x : ℤ_[ℓ]) (hx : ∀ ν, PadicInt.toZModPow (ν + 1) x = a ν) : padicLimit a ha = x := by
  rw [← PadicInt.ext_of_toZModPow]
  intro k
  cases k with
  | zero =>
    have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ ν => rw [toZModPow_padicLimit, hx]

end WeilConjectures.Etale


