-- Prove2me | solution 1 for Young.Hybrid.sum_moduli_eq_tsum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:42.580332+00:00
-- url     : https://prove2.me/submissions/afba3cb5-b40a-4e66-ae45-910e795f2498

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
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_cc.hex_ab.Thm_Young_Hybrid_kCompl_coprime
import Theorems.hex_0e.hex_34.Thm_Young_Hybrid_kCompl_mul_eq
import Theorems.hex_ec.hex_6e.Thm_Young_Hybrid_kPart_mul_eq
import Theorems.hex_3f.hex_5f.Thm_Young_Hybrid_kPart_mul_kCompl
import Theorems.hex_fe.hex_81.Thm_Young_Hybrid_mul_zCoef_eq
import Theorems.hex_f9.hex_48.Thm_Young_Hybrid_w_eq_zero_of_notMem
import Theorems.hex_f1.hex_75.Thm_Young_Hybrid_zCoef_eq_zero
import Mathlib

/-!
# The moduli sum of `S_{≤Y}` as a `Z_{c,d}` series (blueprint, Prop. 5.3)

Fix `r_k = r` (with every prime of `r` dividing `k`), the primitive conductor `c = q'*` and the
coprimality modulus `g`. The sum over moduli `q = r q'` with `c ∣ q'` and `(q', g) = 1` of
`w(q/Q) · q'/φ(q')` is `(c/φ(c)) Σ_m zCoef_{c, kg}(m) w(m/X)` with `X = Q/(rc)`
(`sum_moduli_eq_tsum`). This is the series that `mellin_shift_zCont` evaluates.

* `kPart_mul_eq`, `kCompl_mul_eq`: `q = a b` with `a` `k`-smooth and `(b, k) = 1` has
  `r_k = a`, `q' = b`.
* `div_totient_eq_prod`: `n/φ(n) = ∏_{p ∣ n} p/(p - 1)`.
* `mul_zCoef_eq`: `(c/φ(c)) zCoef_{c,d}(m) = cm/φ(cm)` when `(m, d) = 1`.
-/

open Finset

namespace Young.Hybrid





















end Young.Hybrid



open Finset
open Young
open Young.Hybrid

open scoped Classical in
/-- **The moduli sum as a `Z_{c,kg}` series.** For `r` `k`-smooth and `(c, kg) = 1`,
`Σ_{q, r_k = r, c ∣ q', (q', g) = 1} w(q/Q) q'/φ(q') = (c/φ(c)) Σ_m zCoef_{c,kg}(m) w(m/(Q/(rc)))`. -/
theorem solution (w : YWeight) {Q : ℝ} (hQ : 0 < Q) {k r c g : ℕ}
    (hr0 : r ≠ 0) (hr : ∀ p, p.Prime → p ∣ r → p ∣ k) (hc0 : c ≠ 0)
    (hcd : Nat.Coprime c (k * g)) :
    ∑ q ∈ moduliW Q, (if kPart q k = r ∧ c ∣ kCompl q k ∧ Nat.Coprime (kCompl q k) g then
        (w.w (q / Q) : ℂ) * ((kCompl q k : ℂ) / ((kCompl q k).totient : ℂ)) else 0) =
      (c : ℂ) / (c.totient : ℂ) * ∑' m : ℕ, zCoef c (k * g) m * w.w (m / (Q / (r * c))) := by
  have hrc : (0 : ℝ) < r * c := by positivity
  have hX : ∀ m : ℕ, (m : ℝ) / (Q / (r * c)) = ((r * c * m : ℕ) : ℝ) / Q := fun m ↦ by
    push_cast; field_simp
  -- the value at `q = r c m`
  have hval : ∀ m : ℕ, m ≠ 0 → Nat.Coprime m (k * g) →
      (if kPart (r * c * m) k = r ∧ c ∣ kCompl (r * c * m) k ∧
          Nat.Coprime (kCompl (r * c * m) k) g then
        (w.w ((r * c * m : ℕ) / Q) : ℂ) *
          ((kCompl (r * c * m) k : ℂ) / ((kCompl (r * c * m) k).totient : ℂ)) else 0) =
        (c : ℂ) / (c.totient : ℂ) * (zCoef c (k * g) m * w.w (m / (Q / (r * c)))) := by
    intro m hm hmd
    have hcm0 : c * m ≠ 0 := mul_ne_zero hc0 hm
    have hcmk : Nat.Coprime (c * m) k :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_right_right hcd)
        (Nat.Coprime.coprime_mul_right_right hmd)
    have hcmg : Nat.Coprime (c * m) g :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_left_right hcd)
        (Nat.Coprime.coprime_mul_left_right hmd)
    rw [mul_assoc r c m, kPart_mul_eq hr0 hcm0 hr hcmk, kCompl_mul_eq hr0 hcm0 hr hcmk,
      if_pos ⟨rfl, dvd_mul_right c m, hcmg⟩, ← mul_assoc, hX m, mul_assoc r c m]
    rw [← mul_zCoef_eq hc0 hm hmd]
    ring
  rw [tsum_eq_sum (s := moduliW Q) fun m hm ↦ ?_, mul_sum]
  swap
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · have hm2 : 2 * Q < m := by
        by_contra h; push Not at h
        exact hm (mem_Icc.2 ⟨hm0, Nat.le_floor h⟩)
      have : (m : ℝ) / (Q / (r * c)) ∉ Set.Ioo (1 / 4 : ℝ) 2 := fun h ↦ by
        have h2 := h.2
        rw [hX, div_lt_iff₀ hQ] at h2
        have : (m : ℝ) ≤ ((r * c * m : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (mul_ne_zero hr0 hc0))
        linarith
      rw [w_eq_zero_of_notMem w this]; simp
  symm
  refine sum_bij_ne_zero (fun m _ _ ↦ r * c * m) ?_ ?_ ?_ ?_
  · intro m hm hne
    have hm1 := (mem_Icc.1 hm).1
    have hw : w.w (m / (Q / (r * c))) ≠ 0 := fun h ↦ hne (by simp [h])
    have h2 := (w.supp _ hw).2
    rw [hX, div_lt_iff₀ hQ] at h2
    refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero hr0 hc0) (by omega)),
      Nat.le_floor (by linarith)⟩
  · intro m₁ _ _ m₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero hr0 hc0)) h
  · intro q hq hne
    have hq0 : q ≠ 0 := by have := (mem_Icc.1 hq).1; omega
    have hcond : kPart q k = r ∧ c ∣ kCompl q k ∧ Nat.Coprime (kCompl q k) g := by
      by_contra h; exact hne (if_neg h)
    obtain ⟨h1, ⟨m, hm⟩, h3⟩ := hcond
    have hqe : q = r * c * m := by
      rw [← kPart_mul_kCompl hq0 k, h1, hm, mul_assoc]
    have hm0 : m ≠ 0 := by rintro rfl; simp at hqe; omega
    have hmd : Nat.Coprime m (k * g) := by
      have hk' : Nat.Coprime m k :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro_left c hm.symm) (kCompl_coprime q k)
      have hg' : Nat.Coprime m g := Nat.Coprime.coprime_dvd_left (Dvd.intro_left c hm.symm) h3
      exact Nat.Coprime.mul_right hk' hg'
    have hmQ : m ∈ moduliW Q := by
      refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, le_trans ?_ (mem_Icc.1 hq).2⟩
      rw [hqe]; exact Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (mul_ne_zero hr0 hc0))
    refine ⟨m, hmQ, ?_, hqe.symm⟩
    rw [← hval m hm0 hmd, ← hqe]; exact hne
  · intro m _ hne
    have hm0 : m ≠ 0 := by rintro rfl; simp at hne
    have hmd : Nat.Coprime m (k * g) := by
      by_contra h; exact hne (by rw [zCoef_eq_zero hcd h]; simp)
    exact (hval m hm0 hmd).symm
