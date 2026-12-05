-- Prove2me | Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS
-- name    : WeilConjectures_ArtinApprox_AlgPS
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:38.653484+00:00
-- url     : https://prove2.me/theorems/74fc760d-69d1-5688-b677-5fbb1df4cbf8
-- title:
--   The ring $K\langle x\rangle$ of algebraic power series
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file introduces:
--
--   - instances: $(x_1,\dots,x_n)$ is maximal in $K[x]$; $K[[x]]$ is a henselian local ring (finitely many variables);
--   - `vanishBelow k`: the ideal of series whose coefficients of total degree $<k$ vanish (it contains $(x)^k$);
--   - `AlgPS K n` and `AlgPS.lift`: the $K[x]$-algebra map $K\langle x\rangle\to R$ to a henselian local $K[x]$-algebra $R$ sending $(x)$ into $\mathfrak m_R$;
--   - `toMvPowerSeries` ($\iota$, a $K[x]$-algebra map), `toMvPowerSeriesₖ` (the same as a $K$-algebra map), the $K$-algebra structure `algebraField` and its scalar tower instance;
--   - `algPSImage K n`: the image of $\iota$, a $K$-subalgebra of $K[[x]]$ containing the $x_i$;
--   - `toSumPoly`: the identification $K[x][y_1,\dots,y_N]\to K[x\sqcup y]$, compatible with evaluation.
--
--   **Formalization Note.** This file uses the separately published statement `MvPowerSeries.isAdicComplete_maximalIdeal` (imported as a statement).
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.16 (algebraic Artin approximation), p. 26. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_76.Def_WeilConjectures_ArtinApprox_AlgPSUniv
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty
import Definitions.hex_1c.hex_20.Def_WeilConjectures_Etale_HenselNoethPair
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The ring $K\langle x\rangle$ of algebraic power series -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Vars

variable {σ R : Type*} [CommRing R]

theorem mem_idealOfVars_iff (p : MvPolynomial σ R) :
    p ∈ idealOfVars σ R ↔ constantCoeff p = 0 := by
  rw [← pow_one (idealOfVars σ R), mem_pow_idealOfVars_iff', constantCoeff_eq]
  refine ⟨fun h ↦ h 0 (by simp), fun h x hx ↦ ?_⟩
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hx
  rwa [hx]

theorem idealOfVars_eq_ker : idealOfVars σ R = RingHom.ker (constantCoeff (σ := σ) (R := R)) :=
  Ideal.ext fun p ↦ (mem_idealOfVars_iff p).trans RingHom.mem_ker.symm

/-- The ideal of variables is maximal in a polynomial ring over a field. Registered as an instance. -/
instance isMaximal_idealOfVars {K : Type*} [Field K] : (idealOfVars σ K).IsMaximal := by
  rw [idealOfVars_eq_ker]
  exact RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨C a, constantCoeff_C _ _⟩

end Vars

section PowerSeries

variable {σ K : Type*} [Field K]

theorem mem_maximalIdeal_mvPowerSeries_iff (f : MvPowerSeries σ K) :
    f ∈ maximalIdeal (MvPowerSeries σ K) ↔ MvPowerSeries.constantCoeff f = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]

/-- A power series ring in finitely many variables over a field is henselian local. Registered as an instance. -/
instance henselianLocalRing_mvPowerSeries [Finite σ] : HenselianLocalRing (MvPowerSeries σ K) := by
  have := MvPowerSeries.isAdicComplete_maximalIdeal (σ := σ) (R := K)
  exact henselianLocalRing_of_henselianRing _

theorem algebraMap_mvPolynomial_apply (p : MvPolynomial σ K) :
    algebraMap (MvPolynomial σ K) (MvPowerSeries σ K) p = (p : MvPowerSeries σ K) := by
  simp [MvPowerSeries.algebraMap_apply']

end PowerSeries

section Vanish

variable {σ R : Type*} [CommRing R]

theorem coeff_mul_eq_zero_of_degree_lt {i j : ℕ} {a b : MvPowerSeries σ R}
    (ha : ∀ d : σ →₀ ℕ, d.degree < i → MvPowerSeries.coeff d a = 0)
    (hb : ∀ d : σ →₀ ℕ, d.degree < j → MvPowerSeries.coeff d b = 0) :
    ∀ d : σ →₀ ℕ, d.degree < i + j → MvPowerSeries.coeff d (a * b) = 0 := by
  classical
  intro d hd
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
  by_cases h : p.1.degree < i
  · rw [ha _ h, zero_mul]
  · rw [hb _ (by omega), mul_zero]

variable (σ R) in

/-- The ideal of power series whose coefficients of total degree `< k` vanish. -/
def vanishBelow (k : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ d : σ →₀ ℕ, d.degree < k → MvPowerSeries.coeff d f = 0}
  add_mem' {f g} hf hg d hd := by
    change MvPowerSeries.coeff d (f + g) = 0
    rw [map_add, hf d hd, hg d hd, add_zero]
  zero_mem' d _ := map_zero _
  smul_mem' c f hf := by
    have := coeff_mul_eq_zero_of_degree_lt (i := 0) (a := c)
      (fun d hd ↦ absurd hd (Nat.not_lt_zero _)) hf
    rw [zero_add] at this
    exact this

theorem pow_span_X_le_vanishBelow (k : ℕ) :
    Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) ^ k ≤ vanishBelow σ R k := by
  classical
  induction k with
  | zero => exact fun f _ d hd ↦ absurd hd (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    have h1 : Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) ≤
        vanishBelow σ R 1 := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩ d hd
      rw [MvPowerSeries.coeff_X, if_neg]
      rintro rfl
      simp at hd
    exact coeff_mul_eq_zero_of_degree_lt (ih ha) (h1 hb)

end Vanish

section AlgPS

variable (K : Type u) [Field K] (n : ℕ)

/-- `K⟨x⟩`: the henselization of `(K[x₁, …, x_n], (x))`. -/
abbrev AlgPS : Type u := pairHenselization (idealOfVars (Fin n) K)

variable {K n} in

/-- The `K[x]`-algebra map from `K⟨x⟩` to a henselian local `K[x]`-algebra sending `(x)` into its maximal ideal. -/
abbrev AlgPS.lift {R : Type u} [CommRing R] [Algebra (MvPolynomial (Fin n) K) R]
    [HenselianLocalRing R]
    (hR : (idealOfVars (Fin n) K).map (algebraMap (MvPolynomial (Fin n) K) R) ≤ maximalIdeal R) :
    AlgPS K n →ₐ[MvPolynomial (Fin n) K] R :=
  pairHenselizationLift hR

theorem map_idealOfVars_le_maximalIdeal :
    (idealOfVars (Fin n) K).map (algebraMap (MvPolynomial (Fin n) K) (MvPowerSeries (Fin n) K)) ≤
      maximalIdeal (MvPowerSeries (Fin n) K) := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, mem_maximalIdeal_mvPowerSeries_iff, algebraMap_mvPolynomial_apply,
    MvPolynomial.coe_X, MvPowerSeries.constantCoeff_X]

/-- The canonical `K[x]`-algebra map `K⟨x⟩ → K[[x]]`. -/
def toMvPowerSeries : AlgPS K n →ₐ[MvPolynomial (Fin n) K] MvPowerSeries (Fin n) K :=
  AlgPS.lift (map_idealOfVars_le_maximalIdeal K n)

theorem toMvPowerSeries_algebraMap (p : MvPolynomial (Fin n) K) :
    toMvPowerSeries K n (algebraMap _ _ p) = (p : MvPowerSeries (Fin n) K) := by
  rw [AlgHom.commutes, algebraMap_mvPolynomial_apply]

/-- The `K`-algebra structure on `K⟨x⟩`. Registered as an instance. -/
instance algebraField : Algebra K (AlgPS K n) :=
  Algebra.compHom _ (algebraMap K (MvPolynomial (Fin n) K))

/-- `K → K[x] → K⟨x⟩` is a scalar tower. Registered as an instance. -/
instance instIsScalarTowerMvPolynomialFinAlgPS : IsScalarTower K (MvPolynomial (Fin n) K) (AlgPS K n) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The canonical map `K⟨x⟩ → K[[x]]` as a `K`-algebra map. -/
def toMvPowerSeriesₖ : AlgPS K n →ₐ[K] MvPowerSeries (Fin n) K :=
  (toMvPowerSeries K n).restrictScalars K

theorem toMvPowerSeriesₖ_apply (a : AlgPS K n) :
    toMvPowerSeriesₖ K n a = toMvPowerSeries K n a := rfl

/-- The image of `K⟨x⟩` in `K[[x]]`, as a `K`-subalgebra. -/
def algPSImage : Subalgebra K (MvPowerSeries (Fin n) K) := (toMvPowerSeriesₖ K n).range

theorem X_mem_algPSImage (i : Fin n) :
    (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ∈ algPSImage K n :=
  ⟨algebraMap (MvPolynomial (Fin n) K) _ (X i), by
    change toMvPowerSeries K n _ = _
    rw [toMvPowerSeries_algebraMap, coe_X]⟩

end AlgPS

section Coeffs

variable {K : Type u} [Field K] {n N : ℕ}

/-- The identification of `K[x][y]` with the polynomial ring in the variables `x` and `y`. -/
def toSumPoly :
    MvPolynomial (Fin N) (MvPolynomial (Fin n) K) →+* MvPolynomial (Fin n ⊕ Fin N) K :=
  eval₂Hom (rename Sum.inl : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n ⊕ Fin N) K).toRingHom
    fun j ↦ X (Sum.inr j)

theorem aeval_algebraMap_X {S : Type*} [CommRing S] [Algebra K S]
    [Algebra (MvPolynomial (Fin n) K) S] [IsScalarTower K (MvPolynomial (Fin n) K) S]
    (a : MvPolynomial (Fin n) K) :
    aeval (fun l ↦ algebraMap (MvPolynomial (Fin n) K) S (X l)) a =
      algebraMap (MvPolynomial (Fin n) K) S a := by
  rw [show (fun l ↦ algebraMap (MvPolynomial (Fin n) K) S (X l)) =
      fun l ↦ IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) S (X l) from rfl,
    ← comp_aeval_apply, aeval_X_left_apply]
  rfl

theorem aeval_toSumPoly {S : Type*} [CommRing S] [Algebra K S]
    [Algebra (MvPolynomial (Fin n) K) S] [IsScalarTower K (MvPolynomial (Fin n) K) S]
    (y : Fin N → S) (p : MvPolynomial (Fin N) (MvPolynomial (Fin n) K)) :
    aeval (Sum.elim (fun l ↦ algebraMap (MvPolynomial (Fin n) K) S (X l)) y) (toSumPoly p) =
      aeval y p := by
  have : (aeval (Sum.elim (fun l ↦ algebraMap (MvPolynomial (Fin n) K) S (X l)) y)).toRingHom.comp
      toSumPoly = (aeval (R := MvPolynomial (Fin n) K) y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun j ↦ ?_)
    · simp only [toSumPoly, RingHom.coe_comp, Function.comp_apply, eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, aeval_C]
      exact aeval_algebraMap_X a
    · simp [toSumPoly]
  exact RingHom.congr_fun this p

variable (K n)

variable {K n}

end Coeffs

end WeilConjectures.ArtinApprox


