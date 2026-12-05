-- Prove2me | Definitions.hex_27.hex_15.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy1
-- name    : WeilConjectures_ArtinApprox_AlgPSCompletionHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:31:24.052333+00:00
-- url     : https://prove2.me/theorems/2715bf3a-5368-4e72-bfa8-950ce2a96e6a
-- title:
--   From the completion of $K\langle x\rangle$ to $K[[x]]$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file introduces `quotientPowMap k`: $K\langle x\rangle/\mathfrak m^k\to K[[x]]/(x)^k$ induced by $\iota$ (using $\iota(\mathfrak m^k)\subseteq(x)^k$), compatible with the projections, and `completionToMvPowerSeries`: the induced ring map from the $\mathfrak m$-adic completion of $K\langle x\rangle$ to $K[[x]]$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ce.hex_e6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy3
import Definitions.hex_ce.hex_79.Def_WeilConjectures_ArtinApprox_AlgPSHeavy4
import Definitions.hex_a7.hex_97.Def_WeilConjectures_ArtinApprox_AlgPSCompletion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # From the completion of $K\langle x\rangle$ to $K[[x]]$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial

namespace WeilConjectures.ArtinApprox

universe u

variable (K : Type u) [Field K] (n : ℕ)

theorem le_comap_pow (k : ℕ) : maximalIdeal (AlgPS K n) ^ k ≤
    (spanX K n ^ k).comap (toMvPowerSeries K n : AlgPS K n →+* MvPowerSeries (Fin n) K) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_coe, map_maximalIdeal_pow]

/-- The map `K⟨x⟩ ⧸ 𝔪^k → K[[x]] ⧸ (x)^k` induced by `toMvPowerSeries`. -/
def quotientPowMap (k : ℕ) :
    AlgPS K n ⧸ maximalIdeal (AlgPS K n) ^ k →+* MvPowerSeries (Fin n) K ⧸ spanX K n ^ k :=
  Ideal.quotientMap _ (toMvPowerSeries K n : AlgPS K n →+* MvPowerSeries (Fin n) K)
    (le_comap_pow K n k)

theorem quotientPowMap_mk (k : ℕ) (a : AlgPS K n) :
    quotientPowMap K n k (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (toMvPowerSeries K n a) :=
  Ideal.quotientMap_mk

theorem factorPow_quotientPowMap {m k : ℕ} (hle : m ≤ k)
    (z : AlgPS K n ⧸ maximalIdeal (AlgPS K n) ^ k) :
    Ideal.Quotient.factorPow (spanX K n) hle (quotientPowMap K n k z) =
      quotientPowMap K n m (Ideal.Quotient.factorPow _ hle z) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [quotientPowMap_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, quotientPowMap_mk]

theorem factorPow_comp_quotientPowMap_comp_evalₐ {m k : ℕ} (hle : m ≤ k) :
    (Ideal.Quotient.factorPow (spanX K n) hle).comp ((quotientPowMap K n k).comp
      (AdicCompletion.evalₐ (maximalIdeal (AlgPS K n)) k : AlgPSCompletion K n →+* _)) =
    (quotientPowMap K n m).comp
      (AdicCompletion.evalₐ (maximalIdeal (AlgPS K n)) m : AlgPSCompletion K n →+* _) :=
  RingHom.ext fun z ↦ by
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
    rw [factorPow_quotientPowMap, factorPow_evalₐ]

/-- The ring map from the completion of `K⟨x⟩` to `K[[x]]`. -/
def completionToMvPowerSeries : AlgPSCompletion K n →+* MvPowerSeries (Fin n) K :=
  IsAdicComplete.liftRingHom (spanX K n)
    (fun k ↦ (quotientPowMap K n k).comp
      (AdicCompletion.evalₐ (maximalIdeal (AlgPS K n)) k : AlgPSCompletion K n →+* _))
    (fun hle ↦ factorPow_comp_quotientPowMap_comp_evalₐ K n hle)

theorem mk_completionToMvPowerSeries (k : ℕ) (z : AlgPSCompletion K n) :
    Ideal.Quotient.mk (spanX K n ^ k) (completionToMvPowerSeries K n z) =
      quotientPowMap K n k (AdicCompletion.evalₐ (maximalIdeal (AlgPS K n)) k z) :=
  IsAdicComplete.mk_liftRingHom _ _
    (fun hle ↦ factorPow_comp_quotientPowMap_comp_evalₐ K n hle) k z

variable {K n}

end WeilConjectures.ArtinApprox


