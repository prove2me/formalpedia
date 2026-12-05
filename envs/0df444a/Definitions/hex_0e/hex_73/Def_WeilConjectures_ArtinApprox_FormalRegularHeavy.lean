-- Prove2me | Definitions.hex_0e.hex_73.Def_WeilConjectures_ArtinApprox_FormalRegularHeavy
-- name    : WeilConjectures_ArtinApprox_FormalRegularHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:27.497723+00:00
-- url     : https://prove2.me/theorems/0e731ef2-fbbb-521c-999d-1990bf403754
-- title:
--   Making a power series $x_0$-regular
-- statement:
--   For a nonzero $g\in R[[x_0,\dots,x_n]]$ there are exponents $e_k\neq0$ and $d$ such that, after the change of variables $x_k\mapsto x_k+x_0^{e_k}$ ($k\ge1$; Lean `shiftEquiv`), $g$ is $x_0$-regular of order $d$, i.e. $g(x_0,0,\dots,0)$ has order exactly $d$ (Lean `IsXRegular`); one can take $e_k=M^{k}$ for some $M>0$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.Formal.isXRegular_shiftEquiv_of_colexMin` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_2e.hex_c7.Thm_WeilConjectures_ArtinApprox_Formal_isXRegular_shiftEquiv_of_colexMin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Making a power series $x_0$-regular -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Formal

open MvPowerSeries

universe u v

section Regularize

variable {R : Type v} [CommRing R] {n : ℕ}

theorem exists_isXRegular_shiftEquiv {g : MvPowerSeries (Fin (n + 1)) R} (hg : g ≠ 0) :
    ∃ (M : ℕ) (hM : 0 < M) (d : ℕ),
      IsXRegular (shiftEquiv (fun k : Fin n ↦ M ^ ((k : ℕ) + 1))
        (fun _ ↦ pow_ne_zero _ hM.ne') g) d := by
  obtain ⟨α, hα, hmin⟩ := exists_colexMin hg
  have hM : ∀ i, α i < α.degree + 1 := fun i ↦ Nat.lt_succ_of_le (Finsupp.le_degree i α)
  exact ⟨α.degree + 1, Nat.succ_pos _, _, isXRegular_shiftEquiv_of_colexMin hα hmin hM⟩

theorem exists_shiftEquiv_isXRegular {g : MvPowerSeries (Fin (n + 1)) R} (hg : g ≠ 0) :
    ∃ (e : Fin n → ℕ) (he : ∀ k, e k ≠ 0) (d : ℕ), IsXRegular (shiftEquiv e he g) d := by
  obtain ⟨M, hM, d, h⟩ := exists_isXRegular_shiftEquiv hg
  exact ⟨_, _, d, h⟩

end Regularize

end WeilConjectures.ArtinApprox.Formal


