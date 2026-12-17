-- Prove2me | solution 1 for Young.Hybrid.charPart_delta_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:11:47.8301+00:00
-- url     : https://prove2.me/submissions/326e3360-d283-4eb5-b338-67e07a0f08e5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_81.hex_a1.Thm_Young_Hybrid_deltaFac_eq_prod
import Theorems.hex_8f.hex_62.Thm_Young_Hybrid_deltaFac_sep
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_db.hex_0c.Thm_Young_Hybrid_twist_mul_eq_zero
import Mathlib

/-!
# The separated shifted integrand (blueprint, Prop. 5.3)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` carries
`1[(c, kg) = 1] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁)\bar χ(y₂)} δ_{kg}^{(c)}(s)`, `g = x₁x₂y₁y₂`.

* `charPart_delta_eq`: this is `1[(c, k) = 1] Σ_{S} ∏_{p ∈ S} f_p(s) · A^S_x χ \bar{A'^S_y χ}`,
  with `S` running over the subsets of a fixed finite set of primes (`primeBox k N`),
  `A^S_x = 1[S ⊆ P(kx₁x₂)] α_x δ_{kx₁x₂}(s)` (`sepCoeff`) and `A'^S` the same with `\bar δ`.
  The coprimality `(c, g) = 1` is automatic, since otherwise a character value vanishes, and on
  it `δ^{(c)} = δ^{(1)}`.
* `sum_sepCoeff_le`: `Σ_S |∏_S f_p| Σ_x |A^S_x|² ≪ (kN)^{3ε} Σ |α|²` on `Re s ≥ ε`, and the
  same for `A'^S`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid









theorem primeFactors_subset_primeBox {k : ℕ} (hk : k ≠ 0) {N : ℝ} {u : ℕ × ℕ}
    (hu : u ∈ pairs N) : (k * u.1 * u.2).primeFactors ⊆ primeBox k N := by
  obtain ⟨h1, h2, h3⟩ := mem_pairs hu
  have hle : u.1 * u.2 ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; exact h3)
  refine Nat.primeFactors_mono ?_ (mul_ne_zero hk (Nat.factorial_ne_zero _))
  rw [mul_assoc]
  exact mul_dvd_mul_left k (Nat.dvd_factorial (by positivity) hle)

theorem deltaFac_eq_of_coprime {c d : ℕ} (h : Nat.Coprime c d) (s : ℂ) :
    deltaFac c d s = deltaFac 1 d s := by
  rw [deltaFac_eq_prod, deltaFac_eq_prod]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpc : ¬ p ∣ c := fun hpc ↦ by
    have := Nat.dvd_gcd hpc hpd
    rw [h] at this
    exact hp'.one_lt.ne' (Nat.dvd_one.1 this)
  have hp1 : ¬ p ∣ 1 := fun h1 ↦ hp'.one_lt.ne' (Nat.dvd_one.1 h1)
  unfold deltaLoc
  rw [if_neg hpc, if_neg hp1]















end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The separated integrand**: `1[(c, kg) = 1] charPart · δ_{kg}^{(c)}(s)` is
`1[(c, k) = 1] Σ_{S ⊆ primeBox} ∏_S f_p(s) · A^S_x χ \bar{A'^S_y χ}`. -/
theorem solution (α : ℕ × ℕ → ℂ) {k : ℕ} (hk : k ≠ 0) {N : ℝ} {u v : ℕ × ℕ}
    (hu : u ∈ pairs N) (hv : v ∈ pairs N) (x : Σ j : ℕ, DirichletCharacter ℂ j) {s : ℂ}
    (hs : 0 < s.re) :
    (if Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) then
        charPart α x u v * deltaFac x.1 (k * (u.1 * u.2 * v.1 * v.2)) s else 0) =
      if Nat.Coprime x.1 k then
        ∑ S ∈ (primeBox k N).powerset, (∏ p ∈ S, sepF s p) *
          (twist (sepCoeff α k S s) x u * conj (twist (sepCoeff' α k S s) x v))
      else 0 := by
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  by_cases hg : Nat.Coprime x.1 (u.1 * u.2 * v.1 * v.2)
  swap
  · have h0 : ∀ S, twist (sepCoeff α k S s) x u * conj (twist (sepCoeff' α k S s) x v) = 0 :=
      fun S ↦ twist_mul_eq_zero _ _ x hg
    rw [if_neg (fun h ↦ hg (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) h))]
    simp [h0]
  have hiff : Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) ↔ Nat.Coprime x.1 k := by
    rw [Nat.coprime_mul_iff_right]; tauto
  by_cases hck : Nat.Coprime x.1 k
  swap
  · rw [if_neg (fun h ↦ hck (hiff.1 h)), if_neg hck]
  rw [if_pos (hiff.2 hck), if_pos hck, deltaFac_eq_of_coprime (hiff.2 hck),
    deltaFac_sep hs hk (by omega) (by omega) (by omega) (by omega)]
  set Pu := (k * u.1 * u.2).primeFactors
  set Pv := (k * v.1 * v.2).primeFactors
  have hterm : ∀ S ∈ (primeBox k N).powerset, (∏ p ∈ S, sepF s p) *
      (twist (sepCoeff α k S s) x u * conj (twist (sepCoeff' α k S s) x v)) =
      if S ⊆ Pu ∧ S ⊆ Pv then (∏ p ∈ S, ((deltaLoc 1 s p)⁻¹ - 1)) *
        (charPart α x u v * (deltaFac 1 (k * u.1 * u.2) s * deltaFac 1 (k * v.1 * v.2) s))
      else 0 := by
    intro S _
    unfold twist sepCoeff sepCoeff' charPart sepF
    by_cases h1 : S ⊆ Pu
    · by_cases h2 : S ⊆ Pv
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        simp only [map_mul, Complex.conj_conj]
        ring
      · rw [if_neg h2, if_neg (show ¬ (S ⊆ Pu ∧ S ⊆ Pv) from fun h ↦ h2 h.2)]; simp
    · rw [if_neg h1, if_neg (show ¬ (S ⊆ Pu ∧ S ⊆ Pv) from fun h ↦ h1 h.1)]; simp
  rw [sum_congr rfl hterm, ← sum_filter]
  have hfil : (primeBox k N).powerset.filter (fun S ↦ S ⊆ Pu ∧ S ⊆ Pv) = (Pu ∩ Pv).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h ↦ h.2
    · exact fun h ↦ ⟨h.1.trans (primeFactors_subset_primeBox hk hu), h⟩
  rw [hfil, mul_sum, mul_sum]
  exact sum_congr rfl fun S _ ↦ by ring
