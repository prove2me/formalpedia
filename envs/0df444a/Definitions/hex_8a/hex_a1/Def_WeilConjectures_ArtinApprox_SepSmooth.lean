-- Prove2me | Definitions.hex_8a.hex_a1.Def_WeilConjectures_ArtinApprox_SepSmooth
-- name    : WeilConjectures_ArtinApprox_SepSmooth
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:25:44.092434+00:00
-- url     : https://prove2.me/theorems/8aa17342-08c2-4a1a-936e-8c0df774bcce
-- title:
--   Linear independence of power series under field extension and Frobenius, and the residue map of a kernel
-- statement:
--   - Coefficients give an injective $K$-linear map $K[[x]]\to K^{\mathbb N^{(\sigma)}}$ (`coeffLin`).
--   - A finite $K$-linearly independent family of $K[[x]]$ stays $K'$-linearly independent in $K'[[x]]$ for every field extension $K'/K$ (a nonzero minor of the coefficient matrix persists).
--   - $K[[x]]$ is a domain; in characteristic $p$, the $p$-th powers of a $K$-linearly independent family of power series are $K$-linearly independent.
--   - For a $K$-algebra map $\psi:P\to D$ to a domain, $\ker\psi$ is prime, and the residue map $\rho:P\to\kappa(\ker\psi)$ (`resAlgHom`) vanishes exactly on $\ker\psi$; in particular the kernel of $f\mapsto f(x,\hat y)$, $K[x,y]\to K[[x]]$ (`kerAeval`), is prime (instance `isPrime_kerAeval`).
--
--   These are steps towards the formal smoothness over $K$ of the residue field of this kernel for an arbitrary (not necessarily perfect) field $K$.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Linear independence of power series under field extension and Frobenius, and the residue map of a kernel -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Sep

open IsLocalRing MvPolynomial

universe u v

section PowerSeries

variable {K : Type*} [Field K] {σ : Type*}

/-- The coefficients of a power series, as an injective `K`-linear map `K[[x]] → K^{ℕ^(σ)}`. -/
def coeffLin (K : Type*) [CommRing K] (σ : Type*) :
    MvPowerSeries σ K →ₗ[K] ((σ →₀ ℕ) → K) :=
  LinearMap.pi fun d ↦ MvPowerSeries.coeff d

theorem coeffLin_injective (K : Type*) [CommRing K] (σ : Type*) :
    Function.Injective (coeffLin K σ) := fun _ _ h ↦
  MvPowerSeries.ext fun d ↦ congrFun h d

theorem linearIndependent_map_mvPowerSeries (K' : Type*) [Field K'] [Algebra K K'] {n : ℕ}
    (a : Fin n → MvPowerSeries σ K) (ha : LinearIndependent K a) :
    LinearIndependent K' fun i ↦ MvPowerSeries.map (algebraMap K K') (a i) := by
  classical
  have ha' : LinearIndependent K fun i ↦ coeffLin K σ (a i) :=
    ha.map' _ (LinearMap.ker_eq_bot.mpr (coeffLin_injective K σ))
  obtain ⟨s, -, hdet⟩ := LinearIndependent.exists_det_submatrix_ne_zero _ ha'
  let M' : Matrix (Fin n) (Fin n) K' := Matrix.of fun l j ↦
    MvPowerSeries.coeff (s l) (MvPowerSeries.map (algebraMap K K') (a j))
  have hM' : M'.det ≠ 0 := by
    have : M' = (algebraMap K K').mapMatrix
        (Matrix.of fun l j ↦ coeffLin K σ (a j) (s l)) := by
      ext l j
      simp [M', MvPowerSeries.coeff_map, coeffLin]
    rw [this, ← RingHom.map_det, Ne, map_eq_zero_iff _ (algebraMap K K').injective]
    exact hdet
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero
    (A := M'.transpose) (by rwa [Matrix.det_transpose])
  let E : MvPowerSeries σ K' →ₗ[K'] (Fin n → K') :=
    LinearMap.pi fun l ↦ MvPowerSeries.coeff (s l)
  apply LinearIndependent.of_comp E
  have hE : (E ∘ fun i ↦ MvPowerSeries.map (algebraMap K K') (a i)) = fun i ↦ M'.transpose i := by
    funext i
    ext l
    simp [E, M', Matrix.transpose_apply]
  rw [hE]
  exact hrows

theorem isDomain_mvPowerSeries' (K : Type*) [Field K] (σ : Type*) :
    IsDomain (MvPowerSeries σ K) :=
  NoZeroDivisors.to_isDomain _

theorem linearIndependent_pow_mvPowerSeries (p : ℕ) [hp : Fact p.Prime] [CharP K p] {n : ℕ}
    (a : Fin n → MvPowerSeries σ K) (ha : LinearIndependent K a) :
    LinearIndependent K fun i ↦ a i ^ p := by
  classical
  let K' := AlgebraicClosure K
  have hlin := linearIndependent_map_mvPowerSeries K' a ha
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc i
  choose d hd using fun j ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap K K' (c j)) hp.out.pos
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have hinj : Function.Injective (algebraMap K' (MvPowerSeries σ K')) := by
    intro x y h
    have := congrArg MvPowerSeries.constantCoeff h
    simpa [MvPowerSeries.algebraMap_apply] using this
  have : CharP (MvPowerSeries σ K') p := charP_of_injective_algebraMap hinj p
  have : IsDomain (MvPowerSeries σ K') := isDomain_mvPowerSeries' K' σ
  let φ := MvPowerSeries.map (σ := σ) (algebraMap K K')
  have hφs : ∀ (x : K) (b : MvPowerSeries σ K), φ (x • b) = algebraMap K K' x • φ b := by
    intro x b
    ext m
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_map, map_mul]
  have key : (∑ j, d j • φ (a j)) ^ p = 0 := by
    rw [sum_pow_char]
    have h0 := congrArg φ hc
    rw [map_sum, map_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hφs, map_pow, smul_pow, hd j]
  have hsum := pow_eq_zero_iff hp.out.ne_zero |>.mp key
  have hdi := hlin d hsum i
  have : algebraMap K K' (c i) = 0 := by rw [← hd i, hdi, zero_pow hp.out.ne_zero]
  exact (map_eq_zero_iff _ (algebraMap K K').injective).mp this

end PowerSeries

section Residue

variable {K : Type*} [Field K] {P : Type*} [CommRing P] [Algebra K P]
  {D : Type*} [CommRing D] [IsDomain D] [Algebra K D] (ψ : P →ₐ[K] D)

theorem isPrime_ker_algHom : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _

attribute [local instance] isPrime_ker_algHom

/-- The residue map `P → κ(ker ψ)`, as a `K`-algebra map. -/
abbrev resAlgHom : P →ₐ[K] ResidueField (Localization.AtPrime (RingHom.ker ψ)) :=
  (IsScalarTower.toAlgHom K (Localization.AtPrime (RingHom.ker ψ))
    (ResidueField (Localization.AtPrime (RingHom.ker ψ)))).comp
    (IsScalarTower.toAlgHom K P (Localization.AtPrime (RingHom.ker ψ)))

theorem resAlgHom_eq_zero_iff (g : P) : resAlgHom ψ g = 0 ↔ ψ g = 0 := by
  change residue _ (algebraMap P _ g) = 0 ↔ _
  rw [residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff _ (RingHom.ker ψ) g,
    RingHom.mem_ker]

end Residue

section Smooth

variable {K : Type u} [Field K] {σ : Type v} {τ : Type*} [Fintype σ] [Fintype τ]

/-- The kernel of `f ↦ f(x, ŷ)`, `K[x, y] → K[[x]]`. -/
abbrev kerAeval (ŷ : τ → MvPowerSeries σ K) : Ideal (MvPolynomial (σ ⊕ τ) K) :=
  RingHom.ker (aeval (R := K) (Sum.elim MvPowerSeries.X ŷ))

/-- The kernel of `f ↦ f(x, ŷ)` is prime, `K[[x]]` being a domain. -/
instance isPrime_kerAeval (ŷ : τ → MvPowerSeries σ K) : (kerAeval ŷ).IsPrime :=
  have := isDomain_mvPowerSeries' K σ
  RingHom.ker_isPrime _

end Smooth

end WeilConjectures.ArtinApprox.Sep


