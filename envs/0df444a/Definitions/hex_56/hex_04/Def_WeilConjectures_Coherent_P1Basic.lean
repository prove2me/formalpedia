-- Prove2me | Definitions.hex_56.hex_04.Def_WeilConjectures_Coherent_P1Basic
-- name    : WeilConjectures_Coherent_P1Basic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:55.316126+00:00
-- url     : https://prove2.me/theorems/5604bc9e-d3ab-5d9b-b2bf-e6b6d52d8a79
-- title:
--   Modules on the projective line by two charts: the Čech model and its cohomology groups
-- statement:
--   Let $R$ be a commutative ring and $R[t,t^{-1}]$ (`LaurentRing R`), with $t$ (`tL`), $t^{-1}$ (`uL`), the maps $R[t]\to R[t,t^{-1}]$, $R[s]\to R[t,t^{-1}]$, $s\mapsto t^{-1}$ (`invMap`), and the involution `swap` exchanging $t$ and $t^{-1}$.
--   - Data of a module on $\mathbb P^1_R$: an $R[t]$-module $M$, an $R[s]$-module $N$ and semilinear maps $\alpha:M\to W$, $\beta:N\to W$ to an $R[t,t^{-1}]$-module $W$. `IsP1Module α β`: $\alpha$ and $\beta$ are localizations (every $w$ times a power of $t$, resp. $t^{-1}$, is in the image; kernels are killed by powers of $t$, resp. $s$). `IsCoherent`: $M$ and $N$ are finite.
--   - Čech complex: `d` $=\alpha-\beta:M\times N\to W$ (as $R$-linear maps `αR`, `βR`); $H^0=\ker d$, $H^1=W/\operatorname{im}d$.
--   - Lemmas on clearing denominators in $R[t,t^{-1}]$.
-- source:
--   Auxiliary material of this formalization (algebraic geometry (Čech cohomology on the projective line)), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b4.hex_a5.Def_WeilConjectures_Etale_ProjLineCharts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Modules on the projective line by two charts: the Čech model and its cohomology groups -/

noncomputable section

open Polynomial

namespace WeilConjectures.P1Coherent

open ProjLine

universe u

section laurent

variable (R : Type u) [CommRing R]

/-- The element `t` of `R[t, t⁻¹]`. -/
abbrev tL : LaurentRing R := algebraMap R[X] (LaurentRing R) X

/-- The element `t⁻¹` of `R[t, t⁻¹]`. -/
abbrev uL : LaurentRing R := IsLocalization.Away.invSelf (X : R[X])

theorem tL_mul_uL : tL R * uL R = 1 := IsLocalization.Away.mul_invSelf _

theorem uL_mul_tL : uL R * tL R = 1 := by rw [mul_comm, tL_mul_uL]

theorem tL_pow_mul_uL_pow (k : ℕ) : tL R ^ k * uL R ^ k = 1 := by
  rw [← mul_pow, tL_mul_uL, one_pow]

theorem uL_pow_mul_tL_pow (k : ℕ) : uL R ^ k * tL R ^ k = 1 := by
  rw [mul_comm, tL_pow_mul_uL_pow]

theorem invMap_X : invMap R X = uL R := by simp [invMap]

theorem invMap_C (r : R) : invMap R (C r) = algebraMap R[X] (LaurentRing R) (C r) := by
  simp [invMap]

theorem algebraMap_C (r : R) :
    algebraMap R[X] (LaurentRing R) (C r) = algebraMap R (LaurentRing R) r := by
  rw [IsScalarTower.algebraMap_apply R R[X] (LaurentRing R), Polynomial.algebraMap_eq]

theorem injective_algebraMap : Function.Injective (algebraMap R[X] (LaurentRing R)) :=
  IsLocalization.injective (M := Submonoid.powers (X : R[X])) _
    (Submonoid.powers_le.mpr Polynomial.X_mem_nonzeroDivisors)

theorem isUnit_invMap_X : IsUnit (invMap R X) := by
  rw [invMap_X]; exact isUnit_iff_exists_inv.mpr ⟨tL R, uL_mul_tL R⟩

/-- The involution of `R[t, t⁻¹]` exchanging `t` and `t⁻¹`. -/
def swap : LaurentRing R →+* LaurentRing R :=
  IsLocalization.Away.lift (X : R[X]) (isUnit_invMap_X R)

theorem swap_algebraMap (p : R[X]) : swap R (algebraMap R[X] (LaurentRing R) p) = invMap R p :=
  IsLocalization.Away.lift_eq _ _ _

theorem swap_tL : swap R (tL R) = uL R := by rw [swap_algebraMap, invMap_X]

theorem swap_uL : swap R (uL R) = tL R := by
  have h := congrArg (swap R) (tL_mul_uL R)
  rw [map_mul, map_one, swap_tL] at h
  calc swap R (uL R) = (uL R * tL R) * swap R (uL R) := by rw [uL_mul_tL, one_mul]
    _ = tL R * (uL R * swap R (uL R)) := by ring
    _ = tL R := by rw [h, mul_one]

theorem swap_invMap (p : R[X]) : swap R (invMap R p) = algebraMap R[X] (LaurentRing R) p := by
  have : (swap R).comp (invMap R) = algebraMap R[X] (LaurentRing R) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, invMap_C, swap_algebraMap]
    · simp only [RingHom.coe_comp, Function.comp_apply, invMap_X, swap_uL]
  exact congrArg (fun f ↦ f p) this

theorem swap_swap (w : LaurentRing R) : swap R (swap R w) = w := by
  have : (swap R).comp (swap R) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : R[X]))
    ext p
    · simp [swap_algebraMap, swap_invMap]
    · simp [swap_algebraMap, swap_invMap]
  exact congrArg (fun f ↦ f w) this

theorem exists_algebraMap_eq (w : LaurentRing R) :
    ∃ k : ℕ, ∃ p : R[X], algebraMap R[X] (LaurentRing R) p = tL R ^ k * w := by
  obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj (X : R[X]) w
  exact ⟨k, p, by rw [← hp, mul_comm]⟩

theorem exists_invMap_eq (w : LaurentRing R) :
    ∃ k : ℕ, ∃ p : R[X], invMap R p = uL R ^ k * w := by
  obtain ⟨k, p, hp⟩ := exists_algebraMap_eq R (swap R w)
  refine ⟨k, p, ?_⟩
  have := congrArg (swap R) hp
  rwa [swap_algebraMap, map_mul, map_pow, swap_tL, swap_swap] at this

theorem exists_algebraMap_eq_pi {ι : Type*} [Fintype ι] (g : ι → ℕ) (w : ι → LaurentRing R) :
    ∃ k : ℕ, ∃ p : ι → R[X], ∀ i,
      tL R ^ g i * algebraMap R[X] (LaurentRing R) (p i) = tL R ^ k * w i := by
  choose k p hp using fun i ↦ exists_algebraMap_eq R (w i)
  classical
  refine ⟨∑ i, (k i + g i), fun i ↦ X ^ (∑ j, (k j + g j) - (k i + g i)) * p i, fun i ↦ ?_⟩
  have hle : k i + g i ≤ ∑ j, (k j + g j) :=
    Finset.single_le_sum (f := fun j ↦ k j + g j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [map_mul, map_pow, hp, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2
  omega

theorem exists_invMap_eq_pi {ι : Type*} [Fintype ι] (g : ι → ℕ) (w : ι → LaurentRing R) :
    ∃ k : ℕ, ∃ p : ι → R[X], ∀ i, uL R ^ g i * invMap R (p i) = uL R ^ k * w i := by
  obtain ⟨k, p, hp⟩ := exists_algebraMap_eq_pi R g (fun i ↦ swap R (w i))
  refine ⟨k, p, fun i ↦ ?_⟩
  have := congrArg (swap R) (hp i)
  simpa only [map_mul, map_pow, swap_tL, swap_algebraMap, swap_swap, invMap_X] using this

theorem exists_tL_pow_mul_invMap (g : R[X]) (e : ℕ) (he : g.natDegree < e + 1) :
    ∃ h : R[X], h.natDegree ≤ e ∧
      tL R ^ e * invMap R g = algebraMap R[X] (LaurentRing R) h := by
  refine ⟨∑ i ∈ Finset.range (e + 1), C (g.coeff i) * X ^ (e - i), ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · conv_lhs => rw [as_sum_range' g (e + 1) he]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, invMap_X, invMap_C]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left, pow_add]
    calc tL R ^ i * tL R ^ j * (algebraMap R[X] (LaurentRing R) (C (g.coeff i)) * uL R ^ i)
        = (tL R ^ i * uL R ^ i) * (algebraMap R[X] (LaurentRing R) (C (g.coeff i)) * tL R ^ j) :=
          by ring
      _ = _ := by rw [tL_pow_mul_uL_pow, one_mul]

theorem eq_zero_of_algebraMap_eq_uL_pow_mul (f g : R[X]) (c : ℕ)
    (h : algebraMap R[X] (LaurentRing R) f = uL R ^ (c + 1) * invMap R g) : f = 0 ∧ g = 0 := by
  obtain ⟨q, hq, hq'⟩ := exists_tL_pow_mul_invMap R g g.natDegree (Nat.lt_succ_self _)
  have key : X ^ (c + 1 + g.natDegree) * f = q := by
    apply injective_algebraMap R
    rw [map_mul, map_pow, h, ← hq', pow_add]
    calc tL R ^ (c + 1) * tL R ^ g.natDegree * (uL R ^ (c + 1) * invMap R g)
        = (tL R ^ (c + 1) * uL R ^ (c + 1)) * (tL R ^ g.natDegree * invMap R g) := by ring
      _ = _ := by rw [tL_pow_mul_uL_pow, one_mul]
  have hf : f = 0 := by
    ext d
    rw [coeff_zero, ← coeff_X_pow_mul f (c + 1 + g.natDegree) d, key]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨hf, ?_⟩
  have h0 : invMap R g = 0 := by
    rw [hf, map_zero] at h
    have := congrArg (tL R ^ (c + 1) * ·) h
    simp only [mul_zero] at this
    rw [this, ← mul_assoc, tL_pow_mul_uL_pow, one_mul]
  apply injective_algebraMap R
  rw [← swap_invMap, h0, map_zero, map_zero]

end laurent

variable {R : Type u} [CommRing R]

section defs

variable {M N W : Type*} [AddCommGroup M] [Module R[X] M] [AddCommGroup N] [Module R[X] N]
  [AddCommGroup W] [Module (LaurentRing R) W]

/-- The two chart modules are localizations of the module on the intersection. -/
structure IsP1Module (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (β : N →ₛₗ[invMap R] W) :
    Prop where

  surj_α : ∀ w : W, ∃ k : ℕ, ∃ m : M, α m = tL R ^ k • w

  ker_α : ∀ m : M, α m = 0 → ∃ k : ℕ, (X : R[X]) ^ k • m = 0

  surj_β : ∀ w : W, ∃ k : ℕ, ∃ n : N, β n = uL R ^ k • w

  ker_β : ∀ n : N, β n = 0 → ∃ k : ℕ, (X : R[X]) ^ k • n = 0

/-- Both chart modules are finitely generated. -/
def IsCoherent (_α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (_β : N →ₛₗ[invMap R] W) :
    Prop :=
  Module.Finite R[X] M ∧ Module.Finite R[X] N

variable [Module R M] [IsScalarTower R R[X] M] [Module R N] [IsScalarTower R R[X] N]
  [Module R W] [IsScalarTower R (LaurentRing R) W]

/-- `α` as an `R`-linear map. -/
def αR (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) : M →ₗ[R] W where
  toFun := α
  map_add' := α.map_add
  map_smul' r m := by
    rw [RingHom.id_apply, ← algebraMap_smul R[X] r m, α.map_smulₛₗ, Polynomial.algebraMap_eq,
      algebraMap_C, algebraMap_smul]

/-- `β` as an `R`-linear map. -/
def βR (β : N →ₛₗ[invMap R] W) : N →ₗ[R] W where
  toFun := β
  map_add' := β.map_add
  map_smul' r n := by
    rw [RingHom.id_apply, ← algebraMap_smul R[X] r n, β.map_smulₛₗ, Polynomial.algebraMap_eq,
      invMap_C, algebraMap_C, algebraMap_smul]

@[simp] theorem αR_apply (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (m : M) :
    αR α m = α m := rfl

@[simp] theorem βR_apply (β : N →ₛₗ[invMap R] W) (n : N) : βR β n = β n := rfl

/-- The Čech differential `α - β : M × N → W`. -/
def d (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (β : N →ₛₗ[invMap R] W) :
    M × N →ₗ[R] W :=
  αR α ∘ₗ LinearMap.fst R M N - βR β ∘ₗ LinearMap.snd R M N

@[simp] theorem d_apply (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (β : N →ₛₗ[invMap R] W)
    (x : M × N) : d α β x = α x.1 - β x.2 := rfl

/-- The Čech `H⁰`: the kernel of `d`. -/
abbrev H0 (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (β : N →ₛₗ[invMap R] W) :
    Submodule R (M × N) :=
  LinearMap.ker (d α β)

/-- The Čech `H¹`: the cokernel of `d`. -/
abbrev H1 (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (β : N →ₛₗ[invMap R] W) : Type _ :=
  W ⧸ LinearMap.range (d α β)

theorem mem_H0 (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (β : N →ₛₗ[invMap R] W)
    (x : M × N) : x ∈ H0 α β ↔ α x.1 = β x.2 := by
  simp [sub_eq_zero]

theorem α_mem_range_d (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (β : N →ₛₗ[invMap R] W)
    (m : M) : α m ∈ LinearMap.range (d α β) :=
  ⟨(m, 0), by simp⟩

theorem β_mem_range_d (α : M →ₛₗ[algebraMap R[X] (LaurentRing R)] W) (β : N →ₛₗ[invMap R] W)
    (n : N) : β n ∈ LinearMap.range (d α β) :=
  ⟨(0, -n), by simp⟩

end defs

end WeilConjectures.P1Coherent


