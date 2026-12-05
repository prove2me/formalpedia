-- Prove2me | Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic
-- name    : WeilConjectures_ArtinApprox_Lemma512Generic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:02.372159+00:00
-- url     : https://prove2.me/theorems/031ca799-7d26-5b8e-b1f5-ed4411594151
-- title:
--   The generic Weierstrass division of Lemma 5.12
-- statement:
--   Notation for the proof of Artin's Lemma 5.12. The file introduces:
--
--   - `remPoly a` $=\sum_{l<d}a_lX^l$ and `genPoly a` $=X^d+$`remPoly a` (monic of degree $d$);
--   - `Vars m d` and `Base K n m d`: the generic coefficients ($m\cdot d$ coefficients for the $y_j$ and $d$ for the divisor) and the polynomial ring over $K[x_1,\dots,x_n]$ in them;
--   - `vecGen`, `Hgen`: the generic substitution $y_j=\sum_lY_{jl}x_0^l$ and its effect on a polynomial $p(x,y)$; `Agen`: the generic monic polynomial of degree $d$ in $x_0$;
--   - `eqns g f`: the generic coefficients of the remainders of $g$ and the $f_i$ by `Agen`;
--   - `spec v`, `Φ v`, `ystar v`: the specialization of the generic coefficients to series $v$ in $x_1,\dots,x_n$, and $y^*_j=\sum_lv_{jl}x_0^l$.
--
--   It proves that these constructions are compatible with the subalgebras $R$ of the induction.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Lemma 2.5, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_84.hex_50.Def_WeilConjectures_ArtinApprox_Lemma512Restrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The generic Weierstrass division of Lemma 5.12 -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

section Polys

open Polynomial

variable {T : Type*} [CommRing T] {d : ℕ}

/-- The polynomial `∑_{l<d} a_l X^l`. -/
def remPoly (a : Fin d → T) : T[X] :=
  ∑ l : Fin d, C (a l) * X ^ (l : ℕ)

/-- The monic polynomial `X^d + ∑_{l<d} a_l X^l`. -/
def genPoly (a : Fin d → T) : T[X] :=
  X ^ d + remPoly a

theorem degree_remPoly_lt (a : Fin d → T) : (remPoly a).degree < d :=
  degree_sum_fin_lt a

theorem map_remPoly {S : Type*} [CommRing S] (φ : T →+* S) (a : Fin d → T) :
    (remPoly a).map φ = remPoly (fun l ↦ φ (a l)) := by
  simp [remPoly, Polynomial.map_sum]

theorem genPoly_monic [Nontrivial T] (a : Fin d → T) : (genPoly a).Monic :=
  monic_X_pow_add (degree_remPoly_lt a)

theorem natDegree_genPoly [Nontrivial T] (a : Fin d → T) : (genPoly a).natDegree = d := by
  rw [genPoly, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_remPoly_lt a

theorem map_genPoly {S : Type*} [CommRing S] (φ : T →+* S) (a : Fin d → T) :
    (genPoly a).map φ = genPoly (fun l ↦ φ (a l)) := by
  rw [genPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, map_remPoly, genPoly]

end Polys

section Generic

variable (K : Type u) [Field K] (n m d : ℕ)

/-- The index type of the generic coefficients. -/
abbrev Vars : Type := (Fin m × Fin d) ⊕ Fin d

/-- The polynomial ring in the generic coefficients. -/
abbrev Base : Type u := MvPolynomial (Fin n ⊕ Vars m d) K

/-- The generic substitution vector. -/
def vecGen : Fin (n + 1) ⊕ Fin m → Polynomial (Base K n m d) :=
  Sum.elim (Fin.cons Polynomial.X fun k ↦ Polynomial.C (MvPolynomial.X (Sum.inl k)))
    fun j ↦ remPoly fun l ↦ MvPolynomial.X (Sum.inr (Sum.inl (j, l)))

/-- A polynomial after the generic substitution. -/
def Hgen (p : MvPolynomial (Fin (n + 1) ⊕ Fin m) K) : Polynomial (Base K n m d) :=
  MvPolynomial.aeval (vecGen K n m d) p

/-- The generic monic polynomial of degree `d`. -/
def Agen : Polynomial (Base K n m d) :=
  genPoly fun p ↦ MvPolynomial.X (Sum.inr (Sum.inr p))

theorem Agen_monic : (Agen K n m d).Monic := genPoly_monic _

theorem natDegree_Agen : (Agen K n m d).natDegree = d := natDegree_genPoly _

variable {K n m d}

/-- The generic equations: coefficients of the remainders by `Agen`. -/
def eqns {r : ℕ} (g : MvPolynomial (Fin (n + 1) ⊕ Fin m) K)
    (f : Fin r → MvPolynomial (Fin (n + 1) ⊕ Fin m) K) :
    Option (Fin r) × Fin d → Base K n m d :=
  fun e ↦ (Hgen K n m d (e.1.elim g f) %ₘ Agen K n m d).coeff e.2

/-- Specialization of the generic coefficients to power series. -/
def spec (v : Vars m d → MvPowerSeries (Fin n) K) : Base K n m d →ₐ[K] MvPowerSeries (Fin n) K :=
  MvPolynomial.aeval (Sum.elim MvPowerSeries.X v)

/-- Specialization of generic polynomials to power series in `x₀, …, x_n`. -/
def Φ (v : Vars m d → MvPowerSeries (Fin n) K) : Polynomial (Base K n m d) →+*
    MvPowerSeries (Fin (n + 1)) K :=
  (embedPoly K n).comp (Polynomial.mapRingHom (spec v).toRingHom)

theorem Φ_apply (v : Vars m d → MvPowerSeries (Fin n) K) (Q : Polynomial (Base K n m d)) :
    Φ v Q = embedPoly K n (Q.map (spec v).toRingHom) := rfl

/-- The specialized vector `y*_j = ∑_l v_{jl} x₀^l`. -/
def ystar (v : Vars m d → MvPowerSeries (Fin n) K) (j : Fin m) : MvPowerSeries (Fin (n + 1)) K :=
  embedPoly K n (remPoly fun l ↦ v (Sum.inl (j, l)))

theorem ystar_def (v : Vars m d → MvPowerSeries (Fin n) K) (j : Fin m) :
    ystar v j = embedPoly K n (remPoly fun l ↦ v (Sum.inl (j, l))) := rfl

theorem Φ_vecGen (v : Vars m d → MvPowerSeries (Fin n) K) (i : Fin (n + 1) ⊕ Fin m) :
    Φ v (vecGen K n m d i) = Sum.elim MvPowerSeries.X (ystar v) i := by
  cases i with
  | inl i =>
    cases i using Fin.cases with
    | zero => simp [vecGen, Φ_apply]
    | succ k => simp [vecGen, Φ_apply, spec]
  | inr j =>
    simp only [vecGen, Sum.elim_inr, Φ_apply, ystar_def, map_remPoly]
    congr 2
    funext l
    simp [spec]

theorem map_Agen (v : Vars m d → MvPowerSeries (Fin n) K) :
    (Agen K n m d).map (spec v).toRingHom = genPoly fun p ↦ v (Sum.inr p) := by
  rw [Agen, map_genPoly]
  congr 1
  funext p
  simp [spec]

end Generic

section Mem

variable {K : Type u} [Field K] {n m d : ℕ}

theorem spec_mem {R' : Subalgebra K (MvPowerSeries (Fin n) K)}
    (hX : ∀ k, (MvPowerSeries.X k : MvPowerSeries (Fin n) K) ∈ R')
    {v : Vars m d → MvPowerSeries (Fin n) K} (hv : ∀ w, v w ∈ R') (b : Base K n m d) :
    spec v b ∈ R' := by
  let w : Fin n ⊕ Vars m d → R' := Sum.elim (fun k ↦ ⟨_, hX k⟩) fun z ↦ ⟨_, hv z⟩
  have : spec v b = R'.val (MvPolynomial.aeval w b) := by
    rw [MvPolynomial.comp_aeval_apply]
    simp only [spec]
    congr 2
    funext z
    cases z <;> rfl
  rw [this]
  exact (MvPolynomial.aeval w b).2

theorem Φ_mem {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)}
    (hX : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) K) ∈ R)
    {v : Vars m d → MvPowerSeries (Fin n) K} (hv : ∀ w, v w ∈ restrictSub R)
    (Q : Polynomial (Base K n m d)) : Φ v Q ∈ R := by
  rw [Φ_apply, embedPoly_eq_sum]
  refine R.sum_mem fun l _ ↦ R.mul_mem ?_ (R.pow_mem (hX 0) _)
  rw [Polynomial.coeff_map]
  exact spec_mem (X_mem_restrictSub hX) hv _

theorem ystar_mem {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)}
    (hX : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) K) ∈ R)
    {v : Vars m d → MvPowerSeries (Fin n) K} (hv : ∀ w, v w ∈ restrictSub R) (j : Fin m) :
    ystar v j ∈ R := by
  have := Φ_vecGen v (Sum.inr j)
  rw [Sum.elim_inr] at this
  rw [← this]
  exact Φ_mem hX hv _

end Mem

end WeilConjectures.ArtinApprox.Lemma512


