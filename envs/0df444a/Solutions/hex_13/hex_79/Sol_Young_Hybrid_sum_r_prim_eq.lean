-- Prove2me | solution 1 for Young.Hybrid.sum_r_prim_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:08:33.000456+00:00
-- url     : https://prove2.me/submissions/c270cef3-b71b-40e3-80a9-3e2e3d378e0d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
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
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_06.hex_ef.Thm_Young_Hybrid_char_eq_indC
import Theorems.hex_ea.hex_73.Thm_Young_Hybrid_coprime_of_primes_dvd
import Theorems.hex_cc.hex_ab.Thm_Young_Hybrid_kCompl_coprime
import Theorems.hex_22.hex_8d.Thm_Young_Hybrid_kCompl_dvd
import Theorems.hex_c3.hex_e8.Thm_Young_Hybrid_kCompl_ne_zero
import Theorems.hex_3f.hex_5f.Thm_Young_Hybrid_kPart_mul_kCompl
import Theorems.hex_85.hex_e8.Thm_Young_Hybrid_kPart_pos
import Theorems.hex_bc.hex_0a.Thm_Young_Hybrid_kPart_primes
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_46.hex_95.Thm_Young_Hybrid_mem_primSigma
import Theorems.hex_b5.hex_87.Thm_Young_Hybrid_sum_primitive_mul_conj
import Theorems.hex_bc.hex_e8.Thm_Young_Hybrid_sum_r_eq_tsum
import Mathlib

/-!
# Primitive reduction of the `r`-sum in `O₊` (blueprint, Prop. 5.5, Steps 6–7)

For one pair `m₁ > m₂` (with `D = m₁ − m₂`) the detected `r`-sum of `O₊` is
`∑_r φ(dkr)⁻¹ ∑_{χ mod dkr} χ(m₁) \bar χ(m₂) W(r)`, `W(r) = w(D/(krQ)) (D/kr) k`.

Write `K = kg`, `r = r₀ r₁` with `r₀ = r_K` `K`-smooth and `(r₁, K) = 1`. Then
* the character sum factors as `1[dkr₀] · 1[r₁]` (`charSum_split`), where
  `1[ℓ] = 1[(m₂, ℓ) = 1, m₁ ≡ m₂ (ℓ)]` (`indC`);
* `1[r₁]` is detected by the primitive characters `χ*` of conductor `c ∣ r₁` (`indC_eq_prim`);
* for fixed `r₀` and `χ*`, the sum over `r₁ = cs` is the `Z_{c, KM}` series with the dual
  weight, `M = m₁m₂` (`sum_r_eq_tsum`).

The result is `sum_r_prim_eq`.
-/

open Finset ArithmeticFunction
open scoped ComplexConjugate

namespace Young.Hybrid





theorem totient_ne_zero_complex {n : ℕ} (hn : n ≠ 0) : (n.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'



theorem indC_mul {m₁ m₂ a b : ℕ} (hab : Nat.Coprime a b) :
    indC m₁ m₂ (a * b) = indC m₁ m₂ a * indC m₁ m₂ b := by
  unfold indC
  have h : (Nat.Coprime m₂ (a * b) ∧ (m₁ : ZMod (a * b)) = m₂) ↔
      (Nat.Coprime m₂ a ∧ (m₁ : ZMod a) = m₂) ∧ (Nat.Coprime m₂ b ∧ (m₁ : ZMod b) = m₂) := by
    simp only [ZMod.natCast_eq_natCast_iff, Nat.coprime_mul_iff_right,
      ← Nat.modEq_and_modEq_iff_modEq_mul hab]
    tauto
  by_cases hA : Nat.Coprime m₂ a ∧ (m₁ : ZMod a) = m₂
  · by_cases hB : Nat.Coprime m₂ b ∧ (m₁ : ZMod b) = m₂
    · rw [if_pos (h.2 ⟨hA, hB⟩), if_pos hA, if_pos hB, mul_one]
    · rw [if_neg (fun h' ↦ hB (h.1 h').2), if_pos hA, if_neg hB, mul_zero]
  · rw [if_neg (fun h' ↦ hA (h.1 h').1), if_neg hA, zero_mul]

theorem indC_eq_prim {r : ℕ} (hr : r ≠ 0) (m₁ m₂ : ℕ) :
    indC m₁ m₂ r = (r.totient : ℂ)⁻¹ *
      ∑ x ∈ primSigma r, (if Nat.Coprime (m₁ * m₂) r then x.2 m₁ * conj (x.2 m₂) else 0) := by
  have : NeZero r := ⟨hr⟩
  rw [sum_primitive_mul_conj]
  unfold indC
  split_ifs
  · exact (inv_mul_cancel₀ (totient_ne_zero_complex hr)).symm
  · exact (mul_zero _).symm

/-- **The character sum factors** along `r = r_K · r'`, `K = kg`, for `d ∣ g`. -/
theorem charSum_split {d k g r : ℕ} (hd : d ∣ g) (hg : g ≠ 0) (hk : k ≠ 0) (hr : r ≠ 0)
    (m₁ m₂ : ℕ) :
    ((d * k * r).totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂) =
      indC m₁ m₂ (d * k * kPart r (k * g)) * indC m₁ m₂ (kCompl r (k * g)) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hg (Nat.eq_zero_of_zero_dvd hd)
  rw [char_eq_indC (mul_ne_zero (mul_ne_zero hd0 hk) hr)]
  have e : d * k * r = d * k * kPart r (k * g) * kCompl r (k * g) := by
    rw [mul_assoc (d * k), kPart_mul_kCompl hr]
  rw [e, indC_mul]
  have hc := kCompl_coprime r (k * g)
  refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
  · exact Nat.Coprime.coprime_dvd_left (hd.trans (Dvd.intro_left k rfl)) hc.symm
  · exact Nat.Coprime.coprime_dvd_left (Dvd.intro g rfl) hc.symm
  · exact coprime_of_primes_dvd (kPart_primes r (k * g)) hc



theorem primSigma_subset_allPrim {r B : ℕ} (hr : r ≠ 0) (hrB : r ≤ B) :
    primSigma r ⊆ allPrim B := by
  intro x hx
  obtain ⟨⟨h1, -⟩, h2⟩ := mem_primSigma.1 hx
  exact mem_allPrim.2 ⟨⟨Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero hr),
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) h1).trans hrB⟩, h2⟩

theorem kPart_le' {r : ℕ} (hr : r ≠ 0) (K : ℕ) : kPart r K ≤ r :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hr) ⟨_, (kPart_mul_kCompl hr K).symm⟩





end Young.Hybrid



open Finset ArithmeticFunction
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The detected `r`-sum after the primitive reduction.** For `m₂ < m₁`, `D = m₁ − m₂`,
`d ∣ g`, `K = kg`, `M = m₁m₂` and `B ≥ 4D/(kQ)`, with `a = D/(k r₀ c Q)` for `c = cond(χ*)`:
`∑_{r ≤ B} φ(dkr)⁻¹ ∑_{χ mod dkr} χ(m₁)\bar χ(m₂) W(r) =
  ∑_{r₀ ≤ B, K-smooth} ∑_{χ*, (c, KM) = 1} 1[dkr₀] χ*(m₁)\bar χ*(m₂)
    (Qk/(4a))/φ(c) ∑_s zCoef_{c,KM}(s) w^♯(s/(2a))`. -/
theorem solution (w : YWeight) {Q : ℝ} (hQ : 0 < Q) {d k g B m₁ m₂ : ℕ} (hd : d ∣ g)
    (hg : g ≠ 0) (hk : k ≠ 0) (hm : m₂ < m₁)
    (hB : 4 * ((m₁ - m₂ : ℕ) : ℝ) / (k * Q) ≤ B) :
    ∑ r ∈ Icc 1 B, ((d * k * r).totient : ℂ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂)) *
        wInf w Q ((m₁ - m₂ : ℕ) : ℝ) k r =
      ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
        if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) then
          indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
            (((Q * k / (4 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) : ℝ) : ℂ) /
              (x.1.totient : ℂ) *
              ∑' s : ℕ, zCoef x.1 (k * g * (m₁ * m₂)) s *
                (wDual w).w (s / (2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q)))))
        else 0 := by
  set K := k * g
  set M := m₁ * m₂
  set D : ℝ := ((m₁ - m₂ : ℕ) : ℝ)
  have hD : 0 < D := by
    exact Nat.cast_pos.2 (by omega)
  -- the summand, per `r`
  have per : ∀ r ∈ Icc 1 B, ((d * k * r).totient : ℂ)⁻¹ *
      (∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂)) * wInf w Q D k r =
      ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
        if kPart r K = r₀ ∧ x.1 ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M then
          indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
            (wInf w Q D k r * ((kCompl r K).totient : ℂ)⁻¹)
        else 0 := by
    intro r hr
    have hr0 : r ≠ 0 := by have := (mem_Icc.1 hr).1; omega
    have hrB := (mem_Icc.1 hr).2
    rw [charSum_split hd hg hk hr0, indC_eq_prim (kCompl_ne_zero hr0 K)]
    rw [sum_eq_single (kPart r K)]
    · rw [← sum_subset (primSigma_subset_allPrim (kCompl_ne_zero hr0 K)
        ((Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (kCompl_dvd hr0 K)).trans hrB))]
      · rw [mul_sum, mul_sum, sum_mul]
        refine sum_congr rfl fun x hx ↦ ?_
        have hx1 : x.1 ∣ kCompl r K := ((mem_primSigma.1 hx).1).1
        by_cases hc : Nat.Coprime (kCompl r K) M
        · rw [if_pos (Nat.coprime_comm.1 hc), if_pos ⟨rfl, hx1, hc⟩]
          ring
        · rw [if_neg (fun h ↦ hc (Nat.coprime_comm.1 h)), if_neg (fun h ↦ hc h.2.2)]
          ring
      · intro x hx hx'
        rw [if_neg]
        rintro ⟨-, h1, -⟩
        exact hx' (mem_primSigma.2 ⟨⟨h1, kCompl_ne_zero hr0 K⟩, (mem_allPrim.1 hx).2⟩)
    · intro r₀ _ hne
      exact sum_eq_zero fun x _ ↦ if_neg fun h ↦ hne h.1.symm
    · intro hn
      exact absurd (mem_Icc.2 ⟨kPart_pos r K, (kPart_le' hr0 K).trans hrB⟩) hn
  rw [sum_congr rfl per, sum_comm]
  refine sum_congr rfl fun r₀ hr₀ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  have hr₀0 : r₀ ≠ 0 := by have := (mem_Icc.1 hr₀).1; omega
  have hx0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
  have hfac : ∀ r ∈ Icc 1 B,
      (if kPart r K = r₀ ∧ x.1 ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M then
        indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
          (wInf w Q D k r * ((kCompl r K).totient : ℂ)⁻¹) else 0) =
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (if kPart r K = r₀ ∧ x.1 ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M then
          wInf w Q D k r * ((kCompl r K).totient : ℂ)⁻¹ else 0) := fun r _ ↦ by
    split_ifs <;> ring
  rw [sum_congr rfl hfac, ← mul_sum]
  split_ifs with hcond
  · rw [sum_r_eq_tsum w hQ hD hk hr₀0 hcond.1 hx0 hcond.2 hB]
  · rw [sum_eq_zero, mul_zero]
    intro r hr
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    apply hcond
    have hr0 : r ≠ 0 := by have := (mem_Icc.1 hr).1; omega
    refine ⟨fun p hp hpr ↦ ?_, Nat.Coprime.mul_right ?_ ?_⟩
    · rw [← h1] at hpr; exact kPart_primes r K p hp hpr
    · exact Nat.Coprime.coprime_dvd_left h2 (kCompl_coprime r K)
    · exact Nat.Coprime.coprime_dvd_left h2 h3
