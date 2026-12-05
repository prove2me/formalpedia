-- Prove2me | Definitions.hex_ce.hex_79.Def_WeilConjectures_ArtinApprox_AlgPSHeavy4
-- name    : WeilConjectures_ArtinApprox_AlgPSHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:31.974711+00:00
-- url     : https://prove2.me/theorems/ce79d6f2-3e08-5fad-a263-a089587c9ff5
-- title:
--   The maximal ideal of $K\langle x\rangle$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file proves: the maximal ideal of $K\langle x\rangle$ is $(x)K\langle x\rangle$, it is the kernel of (constant coefficient)$\circ\iota$, and $\iota(\mathfrak m^k)$ generates $(x)^k$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization` (imported as a statement).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.2 (tag 0AGU), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The maximal ideal of $K\langle x\rangle$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section AlgPS

variable (K : Type u) [Field K] (n : ℕ)

theorem maximalIdeal_algPS : maximalIdeal (AlgPS K n) =
    (idealOfVars (Fin n) K).map (algebraMap (MvPolynomial (Fin n) K) (AlgPS K n)) :=
  maximalIdeal_pairHenselization _

theorem map_maximalIdeal_pow (k : ℕ) :
    (maximalIdeal (AlgPS K n) ^ k).map (toMvPowerSeries K n) =
      Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ k := by
  rw [Ideal.map_pow, maximalIdeal_algPS, ← Ideal.map_coe, Ideal.map_map, Ideal.map_span,
    ← Set.range_comp]
  congr 3
  funext i
  simp [algebraMap_mvPolynomial_apply]

theorem maximalIdeal_algPS_eq_ker :
    maximalIdeal (AlgPS K n) =
      RingHom.ker (MvPowerSeries.constantCoeff.comp (toMvPowerSeries K n).toRingHom) := by
  refine (maximalIdeal.isMaximal _).eq_of_le ?_ ?_
  · rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker]
    simp
  · rw [maximalIdeal_algPS, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [algebraMap_mvPolynomial_apply]

theorem mem_maximalIdeal_algPS_iff (a : AlgPS K n) :
    a ∈ maximalIdeal (AlgPS K n) ↔ MvPowerSeries.constantCoeff (toMvPowerSeries K n a) = 0 := by
  rw [maximalIdeal_algPS_eq_ker, RingHom.mem_ker]
  rfl

end AlgPS

end WeilConjectures.ArtinApprox


