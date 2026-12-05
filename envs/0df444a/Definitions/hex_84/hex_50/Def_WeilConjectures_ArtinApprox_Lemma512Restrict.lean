-- Prove2me | Definitions.hex_84.hex_50.Def_WeilConjectures_ArtinApprox_Lemma512Restrict
-- name    : WeilConjectures_ArtinApprox_Lemma512Restrict
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:14:08.697264+00:00
-- url     : https://prove2.me/theorems/8450d292-5c40-5700-8554-739331d144e9
-- title:
--   Restricting a subalgebra to fewer variables
-- statement:
--   For a $K$-subalgebra $R\subseteq K[[x_0,\dots,x_n]]$, the file introduces `inclₐ`: $K[[x_1,\dots,x_n]]\to K[[x_0,\dots,x_n]]$, `restrictSub R`: the subalgebra of $K[[x_1,\dots,x_n]]$ of series whose image lies in $R$, and `restrictSubToSub R`: the inclusion into $R$. It proves that `restrictSub R` contains the $x_k$, and that two roots of a monic polynomial over $K[[x]]$ with the same constant term are equal when the derivative is a unit at one of them.
--
--   **Formalization Note.** This file uses the separately published statement `HenselianLocalRing.existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero` (imported as a statement).
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Lemma 2.5, p. 17. M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS
import Definitions.hex_0f.hex_ed.Def_WeilConjectures_ArtinApprox_FormalWeierstrass
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restricting a subalgebra to fewer variables -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open MvPowerSeries IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K] {n : ℕ}

variable (K n) in

/-- The inclusion `K[[x₁, …, x_n]] → K[[x₀, …, x_n]]`. -/
def inclₐ : MvPowerSeries (Fin n) K →ₐ[K] MvPowerSeries (Fin (n + 1)) K :=
  { incl K n with
    commutes' := fun r ↦ by
      change incl K n (algebraMap K _ r) = algebraMap K _ r
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, incl_C] }

@[simp] theorem inclₐ_apply (a : MvPowerSeries (Fin n) K) : inclₐ K n a = incl K n a := rfl

/-- The series in fewer variables whose image lies in `R`. -/
def restrictSub (R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)) :
    Subalgebra K (MvPowerSeries (Fin n) K) :=
  R.comap (inclₐ K n)

theorem mem_restrictSub {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)}
    {a : MvPowerSeries (Fin n) K} : a ∈ restrictSub R ↔ incl K n a ∈ R :=
  Iff.rfl

theorem X_mem_restrictSub {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)}
    (hX : ∀ i, (X i : MvPowerSeries (Fin (n + 1)) K) ∈ R) (k : Fin n) :
    (X k : MvPowerSeries (Fin n) K) ∈ restrictSub R := by
  rw [mem_restrictSub, incl_X]
  exact hX _

/-- The inclusion of `restrictSub R` into `R`. -/
def restrictSubToSub (R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)) : restrictSub R →ₐ[K] R :=
  ((inclₐ K n).comp (restrictSub R).val).codRestrict R fun a ↦ a.2

@[simp] theorem coe_restrictSubToSub (R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K))
    (a : restrictSub R) :
    ((restrictSubToSub R a : R) : MvPowerSeries (Fin (n + 1)) K) =
      incl K n (a : MvPowerSeries (Fin n) K) :=
  rfl

section Local

variable {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)} [hR : HenselianLocalRing R]

theorem eq_of_isRoot_of_constantCoeff_eq {N : ℕ} (h : Polynomial (MvPowerSeries (Fin N) K))
    (hmonic : h.Monic) {t₁ t₂ : MvPowerSeries (Fin N) K} (h₁ : h.IsRoot t₁) (h₂ : h.IsRoot t₂)
    (hc : constantCoeff t₁ = constantCoeff t₂) (hd : IsUnit (h.derivative.eval t₁)) :
    t₁ = t₂ := by
  have hmap : h.map (algebraMap (MvPowerSeries (Fin N) K) (MvPowerSeries (Fin N) K)) = h := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
  have hres : residue _ t₂ = residue _ t₁ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_mvPowerSeries_iff,
      map_sub, hc, sub_self]
  have key := HenselianLocalRing.existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
    (A₀ := MvPowerSeries (Fin N) K) (MvPowerSeries (Fin N) K) h hmonic (residue _ t₁)
    (by
      rw [hmap, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, h₁.eq_zero,
        map_zero])
    (by
      rw [hmap, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        residue_eq_zero_iff]
      exact fun hm ↦ ((mem_maximalIdeal _).1 hm) hd)
  rw [hmap] at key
  exact key.unique ⟨h₁, rfl⟩ ⟨h₂, hres⟩

end Local

end WeilConjectures.ArtinApprox.Lemma512


