-- Prove2me | solution 1 for StreamDQI.claim_5_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:57:52.338144+00:00
-- url     : https://prove2.me/submissions/8c4d887b-5d30-445f-9fe8-e0f2bbd2326d

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite

set_option autoImplicit false

open Polynomial

open StreamDQI

namespace C51Aux

/-- The Hasse derivatives at `a` of `(X - a)^m h`: they vanish below order `m`, and the order-`m`
one is `h(a)` (read off from the Taylor expansion at `a`). -/
lemma hasse_eval_mul {R : Type*} [CommRing R] (a : R) (m j : ℕ) (h : R[X]) :
    (hasseDeriv j ((X - C a) ^ m * h)).eval a =
      if m ≤ j then (taylor a h).coeff (j - m) else 0 := by
  rw [← taylor_coeff, taylor_mul, taylor_pow]
  have hX : taylor a (X - C a) = X := by simp [taylor_X, taylor_C]
  rw [hX, coeff_X_pow_mul']

lemma evalPt_injective (q : ℕ) [Fact q.Prime] : Function.Injective (evalPt q) := by
  intro i i' h
  unfold evalPt at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  have hi : i.val + 1 < q := by have := i.isLt; omega
  have hi' : i'.val + 1 < q := by have := i'.isLt; omega
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h
  exact Fin.ext (by omega)

/-- Hasse derivatives of a monomial, evaluated. -/
lemma hasse_monomial_eval {R : Type*} [CommRing R] (j r : ℕ) (c x : R) :
    (hasseDeriv j (monomial r c)).eval x = c * (hasseDeriv j (X ^ r : R[X])).eval x := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial, hasseDeriv_monomial, eval_monomial, eval_monomial]
  ring

end C51Aux

open C51Aux in
theorem solution (q ℓ : ℕ) [Fact q.Prime] (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ)
    (e e' : Fin (q - 1) → Sym q ℓ) (hne : e ≠ e')
    (hsyn : GH (Kdim q ℓ) (evalPt q) e = GH (Kdim q ℓ) (evalPt q) e') :
    (q - 1) / 2 + 1 ≤ blockWt (e - e') := by
  classical
  set d := e - e' with hd
  set a := evalPt q with ha
  -- the syndrome of `d` vanishes
  have hGd : ∀ r : Fin (Kdim q ℓ), GH (Kdim q ℓ) a d r = 0 := by
    intro r
    have := congrFun hsyn r
    simp only [GH, hd, Pi.sub_apply] at this ⊢
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [this, sub_self]
  by_contra hcon
  push_neg at hcon
  set S := Finset.univ.filter (fun i => d i ≠ 0) with hS
  have hwt : blockWt d = S.card := by
    unfold blockWt
    rw [hS]
  have hSle : S.card ≤ (q - 1) / 2 := by omega
  have hdne : d ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i0, hi0⟩ : ∃ i0, d i0 ≠ 0 := by
    by_contra h; push_neg at h; exact hdne (funext h)
  have hi0S : i0 ∈ S := by simp [hS, hi0]
  set T := Finset.univ.filter (fun j : Fin ℓ => d i0 j ≠ 0) with hT
  have hTne : T.Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j, d i0 j ≠ 0 := by
      by_contra h; push_neg at h; exact hi0 (funext h)
    exact ⟨j, by simp [hT, hj]⟩
  set j0 := T.max' hTne with hj0def
  have hj0 : d i0 j0 ≠ 0 := by
    have := T.max'_mem hTne
    simpa [hT] using this
  have hj0max : ∀ j, j0 < j → d i0 j = 0 := by
    intro j hj
    by_contra hne'
    have hmem : j ∈ T := by simp [hT, hne']
    exact absurd (T.le_max' j hmem) (not_le.mpr hj)
  set h := ∏ i ∈ S.erase i0, (X - C (a i)) ^ ℓ with hh
  set f := (X - C (a i0)) ^ (j0 : ℕ) * h with hf
  -- degree bound
  have hdeg : f.natDegree < Kdim q ℓ := by
    have h1 : f.natDegree ≤ (j0 : ℕ) + (S.erase i0).card * ℓ := by
      refine natDegree_mul_le.trans (add_le_add ?_ ?_)
      · refine natDegree_pow_le.trans ?_
        rw [natDegree_X_sub_C, mul_one]
      · refine (natDegree_prod_le _ _).trans ?_
        calc ∑ i ∈ S.erase i0, ((X - C (a i)) ^ ℓ).natDegree
            ≤ ∑ _i ∈ S.erase i0, ℓ := by
              refine Finset.sum_le_sum fun i _ => natDegree_pow_le.trans ?_
              rw [natDegree_X_sub_C, mul_one]
          _ = (S.erase i0).card * ℓ := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : (S.erase i0).card + 1 = S.card := Finset.card_erase_add_one hi0S
    have hj0lt : (j0 : ℕ) < ℓ := j0.isLt
    have h3 : ℓ * ((q - 1) / 2) ≤ Kdim q ℓ := by
      unfold Kdim
      rw [Nat.le_div_iff_mul_le (by norm_num), Nat.mul_assoc]
      exact Nat.mul_le_mul_left ℓ (Nat.div_mul_le_self (q - 1) 2)
    have h4 : S.card * ℓ ≤ ℓ * ((q - 1) / 2) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left ℓ hSle
    have h5 : (j0 : ℕ) + (S.erase i0).card * ℓ < S.card * ℓ := by
      rw [← h2, Nat.add_mul, Nat.one_mul]; omega
    omega
  -- the pairing `Φ(g) = Σ_i ⟨J_ℓ g(a_i), d_i⟩`
  set Φ : (ZMod q)[X] → ZMod q :=
    fun g => ∑ i, ∑ j : Fin ℓ, (hasseDeriv (j : ℕ) g).eval (a i) * d i j with hΦ
  -- `Φ` vanishes on polynomials of degree `< K` because the syndrome of `d` vanishes
  have hΦ0 : Φ f = 0 := by
    have hfs : f = ∑ r ∈ Finset.range (Kdim q ℓ), monomial r (f.coeff r) := as_sum_range' f _ hdeg
    have hev : ∀ (j : ℕ) (x : ZMod q), (hasseDeriv j f).eval x =
        ∑ r ∈ Finset.range (Kdim q ℓ), f.coeff r * (hasseDeriv j (X ^ r : (ZMod q)[X])).eval x := by
      intro j x
      conv_lhs => rw [hfs]
      rw [map_sum, eval_finsetSum]
      exact Finset.sum_congr rfl fun r _ => hasse_monomial_eval j r _ x
    have : Φ f = ∑ r ∈ Finset.range (Kdim q ℓ),
        f.coeff r * ∑ i, ∑ j : Fin ℓ, (hasseDeriv (j : ℕ) (X ^ r : (ZMod q)[X])).eval (a i) * d i j := by
      simp only [hΦ, hev, Finset.sum_mul, Finset.mul_sum]
      calc ∑ i, ∑ j : Fin ℓ, ∑ r ∈ Finset.range (Kdim q ℓ),
            f.coeff r * (hasseDeriv (j : ℕ) (X ^ r : (ZMod q)[X])).eval (a i) * d i j
          = ∑ i, ∑ r ∈ Finset.range (Kdim q ℓ), ∑ j : Fin ℓ,
            f.coeff r * ((hasseDeriv (j : ℕ) (X ^ r : (ZMod q)[X])).eval (a i) * d i j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
            ring
        _ = _ := Finset.sum_comm
    rw [this]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrK : r < Kdim q ℓ := Finset.mem_range.mp hr
    have := hGd ⟨r, hrK⟩
    simp only [GH] at this
    rw [this, mul_zero]
  -- but `Φ(f) = (h(a_{i0})) · d_{i0, j0} ≠ 0`
  have hΦne : Φ f ≠ 0 := by
    have hother : ∀ i, i ≠ i0 → ∑ j : Fin ℓ, (hasseDeriv (j : ℕ) f).eval (a i) * d i j = 0 := by
      intro i hi
      by_cases hiS : i ∈ S
      · have hiS' : i ∈ S.erase i0 := Finset.mem_erase.mpr ⟨hi, hiS⟩
        have hfi : f = (X - C (a i)) ^ ℓ *
            ((X - C (a i0)) ^ (j0 : ℕ) * ∏ i' ∈ (S.erase i0).erase i, (X - C (a i')) ^ ℓ) := by
          rw [hf, hh, ← Finset.mul_prod_erase _ _ hiS']
          ring
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hfi, hasse_eval_mul, if_neg (not_le.mpr j.isLt), zero_mul]
      · have : d i = 0 := by
          by_contra hdi; exact hiS (by simp [hS, hdi])
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [this, Pi.zero_apply, mul_zero]
    have hsum : Φ f = ∑ j : Fin ℓ, (hasseDeriv (j : ℕ) f).eval (a i0) * d i0 j := by
      simp only [hΦ]
      rw [Finset.sum_eq_single i0 (fun i _ hi => hother i hi) (by simp)]
    have hsum2 : ∑ j : Fin ℓ, (hasseDeriv (j : ℕ) f).eval (a i0) * d i0 j =
        h.eval (a i0) * d i0 j0 := by
      rw [Finset.sum_eq_single j0]
      · rw [hf, hasse_eval_mul, if_pos le_rfl, Nat.sub_self, taylor_coeff_zero]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · rw [hf, hasse_eval_mul, if_neg (not_le.mpr (Fin.lt_def.mp hlt)), zero_mul]
        · rw [hj0max j hgt, mul_zero]
      · simp
    rw [hsum, hsum2]
    refine mul_ne_zero ?_ hj0
    rw [hh, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
    intro heq
    exact (Finset.mem_erase.mp hi).1 (evalPt_injective q heq).symm
  exact hΦne hΦ0
