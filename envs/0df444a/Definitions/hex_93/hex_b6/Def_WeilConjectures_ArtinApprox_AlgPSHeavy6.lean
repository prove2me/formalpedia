-- Prove2me | Definitions.hex_93.hex_b6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy6
-- name    : WeilConjectures_ArtinApprox_AlgPSHeavy6
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:15.91872+00:00
-- url     : https://prove2.me/theorems/93b64b23-070f-52c7-ab01-ccc80b23485f
-- title:
--   The image of $K\langle x\rangle$ in $K[[x]]$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. The file registers the instance that the image of $\iota$ is a henselian local ring, describes its maximal ideal (series with zero constant term), and proves that `T_K' K n` gives, for systems over $K[x]$ with a formal solution in $K[[x]]$, solutions in $K\langle x\rangle$ approximating it modulo $(x)^c$.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.16 (algebraic Artin approximation), p. 26. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ce.hex_79.Def_WeilConjectures_ArtinApprox_AlgPSHeavy4
import Definitions.hex_26.hex_74.Def_WeilConjectures_ArtinApprox_AlgPSHeavy5
import Definitions.hex_17.hex_35.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy1
import Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The image of $K\langle x\rangle$ in $K[[x]]$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section AlgPS

variable (K : Type u) [Field K] (n : ℕ)

/-- The image of `K⟨x⟩` in `K[[x]]` is henselian local. Registered as an instance. -/
instance henselianLocalRing_algPSImage : HenselianLocalRing (algPSImage K n) :=
  henselianLocalRing_of_ringEquiv (equivImage K n).toRingEquiv

theorem mem_maximalIdeal_algPSImage_iff (x : algPSImage K n) :
    x ∈ maximalIdeal (algPSImage K n) ↔
      MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin n) K) = 0 := by
  obtain ⟨a, rfl⟩ := (equivImage K n).surjective x
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff (equivImage K n), ← mem_nonunits_iff,
    ← mem_maximalIdeal, mem_maximalIdeal_algPS_iff, coe_equivImage]

theorem exists_approx_sum_of_T_K' (h : T_K' K n) {m r : ℕ}
    (f : Fin r → MvPolynomial (Fin n ⊕ Fin m) K) (ŷ : Fin m → MvPowerSeries (Fin n) K)
    (hf : ∀ i, aeval (Sum.elim MvPowerSeries.X ŷ) (f i) = 0) (c : ℕ) :
    ∃ y : Fin m → AlgPS K n,
      (∀ i, aeval (Sum.elim (fun l ↦ algebraMap (MvPolynomial (Fin n) K) (AlgPS K n) (X l)) y)
        (f i) = 0) ∧
      ∀ j, toMvPowerSeries K n (y j) - ŷ j ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c := by
  obtain ⟨yt, hyt, hc⟩ := h (algPSImage K n) (X_mem_algPSImage K n)
    (mem_maximalIdeal_algPSImage_iff K n) m r f ŷ hf c
  choose y hy using fun j ↦ (yt j).2
  replace hy : ∀ j, toMvPowerSeriesₖ K n (y j) = yt j := hy
  have hcomp : (fun v ↦ toMvPowerSeriesₖ K n (Sum.elim
      (fun l ↦ algebraMap (MvPolynomial (Fin n) K) (AlgPS K n) (X l)) y v)) =
      Sum.elim MvPowerSeries.X fun j ↦ (yt j : MvPowerSeries (Fin n) K) := by
    funext v
    rcases v with l | j
    · simp only [Sum.elim_inl, toMvPowerSeriesₖ_apply, toMvPowerSeries_algebraMap, coe_X]
    · simp only [Sum.elim_inr, hy]
  refine ⟨y, fun i ↦ toMvPowerSeries_injective K n ?_, fun j ↦ ?_⟩
  · rw [map_zero, ← toMvPowerSeriesₖ_apply, comp_aeval_apply, hcomp]
    exact hyt i
  · rw [← toMvPowerSeriesₖ_apply, hy]
    exact hc j

end AlgPS

section Coeffs

variable {K : Type u} [Field K] {n N : ℕ}

variable (K n)

theorem exists_approx_of_T_K' (h : T_K' K n) {r : ℕ}
    (f : Fin r → MvPolynomial (Fin N) (MvPolynomial (Fin n) K))
    (ŷ : Fin N → MvPowerSeries (Fin n) K) (hf : ∀ i, aeval ŷ (f i) = 0) (c : ℕ) :
    ∃ y : Fin N → AlgPS K n, (∀ i, aeval y (f i) = 0) ∧
      ∀ j, toMvPowerSeries K n (y j) - ŷ j ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c := by
  have hX : (Sum.elim MvPowerSeries.X ŷ : Fin n ⊕ Fin N → MvPowerSeries (Fin n) K) =
      Sum.elim (fun l ↦ algebraMap (MvPolynomial (Fin n) K) (MvPowerSeries (Fin n) K) (X l)) ŷ := by
    funext v
    rcases v with l | j
    · simp [algebraMap_mvPolynomial_apply]
    · rfl
  obtain ⟨y, hy, hc⟩ := exists_approx_sum_of_T_K' K n h (fun i ↦ toSumPoly (f i)) ŷ
    (fun i ↦ by rw [hX, aeval_toSumPoly]; exact hf i) c
  exact ⟨y, fun i ↦ (aeval_toSumPoly y (f i)).symm.trans (hy i), hc⟩

variable {K n}

end Coeffs

end WeilConjectures.ArtinApprox


