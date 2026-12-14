-- Prove2me | solution 1 for SuperBAE.Restriction.bae_restriction
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:30:22.821747+00:00
-- url     : https://prove2.me/submissions/ab54198d-b497-4575-8b1e-e260cf68b2d5

import Mathlib
import Definitions.hex_f7.hex_e2.Def_SuperBAE_Restriction_Model

open SuperBAE.Restriction

namespace P2M_0c0389f7

lemma sgn_ne (odd : ℕ → Bool) (i : ℕ) : sgn odd i ≠ 0 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_mul_self (odd : ℕ → Bool) (i : ℕ) : sgn odd i * sgn odd i = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_del_lt (k : ℕ) (odd : ℕ → Bool) (i : ℕ) (h : i < k) :
    sgn (delGrading k odd) i = sgn odd i := by
  unfold sgn delGrading; rw [if_pos h]

lemma sgn_del_ge (k : ℕ) (odd : ℕ → Bool) (i : ℕ) (h : k ≤ i) :
    sgn (delGrading k odd) i = sgn odd (i + 2) := by
  have h' : ¬ i < k := by omega
  unfold sgn delGrading; rw [if_neg h']

lemma sgn_succ (odd : ℕ → Bool) (k : ℕ) (hA1 : odd k ≠ odd (k + 1)) :
    sgn odd (k + 1) = - sgn odd k := by
  unfold sgn
  cases h : odd k <;> cases h' : odd (k + 1) <;> simp_all

lemma psum_del_lt (k : ℕ) (odd : ℕ → Bool) (n : ℕ) (h : n < k) :
    ∑ l ∈ Finset.Icc 1 n, sgn (delGrading k odd) l = ∑ l ∈ Finset.Icc 1 n, sgn odd l := by
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_Icc] at hl
  exact sgn_del_lt k odd l (by omega)

lemma psum_del_ge (k : ℕ) (odd : ℕ → Bool) (hk : 1 ≤ k) (hA1 : odd k ≠ odd (k + 1))
    (n : ℕ) (h : k - 1 ≤ n) :
    ∑ l ∈ Finset.Icc 1 n, sgn (delGrading k odd) l = ∑ l ∈ Finset.Icc 1 (n + 2), sgn odd l := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [psum_del_lt k odd (k - 1) (by omega)]
    have e : k - 1 + 2 = (k - 1 + 1) + 1 := by omega
    rw [e, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have e2 : k - 1 + 1 = k := by omega
    rw [e2, sgn_succ odd k hA1]
    ring
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, sgn_del_ge k odd (n + 1) (by omega)]
    have e : n + 1 + 2 = (n + 2) + 1 := by omega
    rw [e, Finset.sum_Icc_succ_top (a := 1) (b := n + 2) (by omega)]

lemma nLoop_del (k : ℕ) (odd : ℕ → Bool) (d : ℕ) (hk : 1 ≤ k) (hA1 : odd k ≠ odd (k + 1))
    (hd : k + 2 ≤ d) : nLoop (delGrading k odd) (d - 2) = nLoop odd d := by
  unfold nLoop
  rw [psum_del_ge k odd hk hA1 (d - 2) (by omega)]
  congr 2
  omega

lemma lam_del_lt (L : ℕ) (k : ℕ) (odd : ℕ → Bool) (d : ℕ) (hk : 2 ≤ k)
    (hA1 : odd k ≠ odd (k + 1)) (hd : k + 2 ≤ d) (i : ℕ) (h : i < k) (u : ℂ) :
    lam L (delGrading k odd) (d - 2) i u = lam L odd d i u := by
  unfold lam
  rw [nLoop_del k odd d (by omega) hA1 hd]
  by_cases h1 : i = 1
  · subst h1
    rw [if_pos rfl, if_pos rfl, sgn_del_lt k odd 1 (by omega)]
  · have h2 : ¬ i = d - 2 := by omega
    have h3 : ¬ i = d := by omega
    rw [if_neg h1, if_neg h1, if_neg h2, if_neg h3]

lemma lam_del_ge (L : ℕ) (k : ℕ) (odd : ℕ → Bool) (d : ℕ) (hk : 2 ≤ k)
    (hA1 : odd k ≠ odd (k + 1)) (hd : k + 2 ≤ d) (i : ℕ) (h : k ≤ i) (u : ℂ) :
    lam L (delGrading k odd) (d - 2) i u = lam L odd d (i + 2) u := by
  unfold lam
  rw [nLoop_del k odd d (by omega) hA1 hd]
  have h2 : ¬ i = 1 := by omega
  have h3 : ¬ i + 2 = 1 := by omega
  rw [if_neg h2, if_neg h3]
  by_cases h1 : i = d - 2
  · have h4 : i + 2 = d := by omega
    rw [if_pos h1, if_pos h4, sgn_del_ge k odd (d - 2) (by omega)]
    have e : d - 2 + 2 = d := by omega
    rw [e]
  · have h4 : ¬ i + 2 = d := by omega
    rw [if_neg h1, if_neg h4]

lemma Q_del_lt (k : ℕ) (roots : ℕ → Finset ℂ) (d : ℕ) (hd : k + 2 ≤ d) (i : ℕ) (h : i < k)
    (u : ℂ) : Q (d - 2) (delRoots k roots) i u = Q d roots i u := by
  unfold Q delRoots
  rw [if_pos h]
  by_cases h1 : 1 ≤ i
  · rw [if_pos ⟨h1, by omega⟩, if_pos ⟨h1, by omega⟩]
  · rw [if_neg (by omega), if_neg (by omega)]

lemma Q_del_ge (k : ℕ) (roots : ℕ → Finset ℂ) (d : ℕ) (hk : 1 ≤ k) (hd : k + 2 ≤ d) (i : ℕ) (h : k ≤ i)
    (u : ℂ) : Q (d - 2) (delRoots k roots) i u = Q d roots (i + 2) u := by
  unfold Q delRoots
  have h' : ¬ i < k := by omega
  rw [if_neg h']
  by_cases h1 : i ≤ d - 2 - 1
  · rw [if_pos ⟨by omega, h1⟩, if_pos ⟨by omega, by omega⟩]
  · rw [if_neg (by omega), if_neg (by omega)]


lemma bae_del_lt (L k : ℕ) (odd : ℕ → Bool) (d : ℕ) (roots : ℕ → Finset ℂ) (hk : 2 ≤ k)
    (hA1 : odd k ≠ odd (k + 1)) (hd : k + 2 ≤ d) (j : ℕ) (hj : j + 1 < k) (u : ℂ) :
    bae L (delGrading k odd) (d - 2) (delRoots k roots) j u ↔ bae L odd d roots j u := by
  unfold bae
  simp only [lam_del_lt L k odd d hk hA1 hd j (by omega),
    lam_del_lt L k odd d hk hA1 hd (j + 1) hj,
    sgn_del_lt k odd j (by omega), sgn_del_lt k odd (j + 1) hj,
    Q_del_lt k roots d hd (j - 1) (by omega), Q_del_lt k roots d hd j (by omega),
    Q_del_lt k roots d hd (j + 1) hj]

lemma bae_del_ge (L k : ℕ) (odd : ℕ → Bool) (d : ℕ) (roots : ℕ → Finset ℂ) (hk : 2 ≤ k)
    (hA1 : odd k ≠ odd (k + 1)) (hd : k + 2 ≤ d) (j : ℕ) (hj : k + 1 ≤ j) (u : ℂ) :
    bae L (delGrading k odd) (d - 2) (delRoots k roots) j u ↔ bae L odd d roots (j + 2) u := by
  unfold bae
  simp only [lam_del_ge L k odd d hk hA1 hd j (by omega),
    lam_del_ge L k odd d hk hA1 hd (j + 1) (by omega),
    sgn_del_ge k odd j (by omega), sgn_del_ge k odd (j + 1) (by omega),
    Q_del_ge k roots d (by omega) hd (j - 1) (by omega),
    Q_del_ge k roots d (by omega) hd j (by omega),
    Q_del_ge k roots d (by omega) hd (j + 1) (by omega)]
  have e1 : j - 1 + 2 = j + 2 - 1 := by omega
  have e2 : j + 1 + 2 = j + 2 + 1 := by omega
  rw [e1, e2]

lemma bae_del_k (L k : ℕ) (odd : ℕ → Bool) (d : ℕ) (roots : ℕ → Finset ℂ) (hk : 2 ≤ k)
    (hA1 : odd k ≠ odd (k + 1)) (hd : k + 2 ≤ d) (hR1 : roots (k - 1) = roots (k + 1))
    (u : ℂ) :
    bae L (delGrading k odd) (d - 2) (delRoots k roots) k u ↔ bae L odd d roots (k + 2) u := by
  have hQ : ∀ v, Q d roots (k - 1) v = Q d roots (k + 1) v := by
    intro v; unfold Q
    rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, hR1]
  unfold bae
  simp only [lam_del_ge L k odd d hk hA1 hd k le_rfl,
    lam_del_ge L k odd d hk hA1 hd (k + 1) (by omega),
    sgn_del_ge k odd k le_rfl, sgn_del_ge k odd (k + 1) (by omega),
    Q_del_lt k roots d hd (k - 1) (by omega),
    Q_del_ge k roots d (by omega) hd k le_rfl,
    Q_del_ge k roots d (by omega) hd (k + 1) (by omega), hQ]
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 1 + 2 = k + 2 + 1 := by omega
  rw [e1, e2]

lemma bae_del_km1 (L k : ℕ) (odd : ℕ → Bool) (d : ℕ) (roots : ℕ → Finset ℂ) (hk : 2 ≤ k)
    (hA1 : odd k ≠ odd (k + 1)) (hd : k + 2 ≤ d) (u : ℂ) :
    bae L (delGrading k odd) (d - 2) (delRoots k roots) (k - 1) u ↔
      lam L odd d (k - 1) u / lam L odd d (k + 2) u =
        -(sgn odd (k - 1) * sgn odd (k + 2)) *
          (Q d roots (k - 1 - 1) u * Q d roots (k - 1) (u + sgn odd (k + 2)) *
              Q d roots (k + 2) (u - sgn odd (k + 2))) /
          (Q d roots (k - 1 - 1) (u + sgn odd (k - 1)) * Q d roots (k - 1) (u - sgn odd (k - 1)) *
              Q d roots (k + 2) u) := by
  unfold bae
  have e : k - 1 + 1 = k := by omega
  rw [e]
  simp only [lam_del_lt L k odd d hk hA1 hd (k - 1) (by omega),
    lam_del_ge L k odd d hk hA1 hd k le_rfl,
    sgn_del_lt k odd (k - 1) (by omega), sgn_del_ge k odd k le_rfl,
    Q_del_lt k roots d hd (k - 1 - 1) (by omega),
    Q_del_lt k roots d hd (k - 1) (by omega),
    Q_del_ge k roots d (by omega) hd k le_rfl]

lemma alg_k (s G A0 As Bs : ℂ) (hs : s * s = 1) (hG : G ≠ 0) (hA0 : A0 ≠ 0) (hAs : As ≠ 0)
    (hBs : Bs ≠ 0) : G / G = -(s * -s) * (A0 * Bs * As) / (As * Bs * A0) := by
  rw [div_self hG]
  field_simp
  linear_combination (-1 : ℂ) * hs

lemma alg_prod (a b s G Lkm1 Lk2 C0 Ca Aa As Ab B0 Bs D0 Db : ℂ) (hs : s * s = 1)
    (hG : G ≠ 0) (hB0 : B0 ≠ 0) (hBs : Bs ≠ 0) (hAs : As ≠ 0) (hCa : Ca ≠ 0) (hAa : Aa ≠ 0)
    (hD0 : D0 ≠ 0) (hLk2 : Lk2 ≠ 0)
    (h1 : Lkm1 / G = -(a * s) * (C0 * As * Bs) / (Ca * Aa * B0))
    (h3 : G / Lk2 = -(-s * b) * (B0 * Ab * Db) / (Bs * As * D0)) :
    Lkm1 / Lk2 = -(a * b) * (C0 * Ab * Db) / (Ca * Aa * D0) := by
  have key : Lkm1 / Lk2 = (Lkm1 / G) * (G / Lk2) := by
    field_simp
  rw [key, h1, h3]
  field_simp
  linear_combination (-(a * b * C0 * Ab * Db)) * hs

lemma alg_div (a b s G Lkm1 Lk2 C0 Ca Aa As Ab B0 Bs D0 Db : ℂ) (hs : s * s = 1)
    (hG : G ≠ 0) (hB0 : B0 ≠ 0) (hBs : Bs ≠ 0) (hAs : As ≠ 0) (hCa : Ca ≠ 0) (hAa : Aa ≠ 0)
    (hD0 : D0 ≠ 0) (hLk2 : Lk2 ≠ 0) (hLkm1 : Lkm1 ≠ 0)
    (h1 : Lkm1 / G = -(a * s) * (C0 * As * Bs) / (Ca * Aa * B0))
    (h2 : Lkm1 / Lk2 = -(a * b) * (C0 * Ab * Db) / (Ca * Aa * D0)) :
    G / Lk2 = -(-s * b) * (B0 * Ab * Db) / (Bs * As * D0) := by
  have hR1 : Lkm1 / G ≠ 0 := div_ne_zero hLkm1 hG
  have key : Lkm1 / Lk2 = (Lkm1 / G) * (G / Lk2) := by
    field_simp
  have hprod : -(a * b) * (C0 * Ab * Db) / (Ca * Aa * D0) =
      (-(a * s) * (C0 * As * Bs) / (Ca * Aa * B0)) *
        (-(-s * b) * (B0 * Ab * Db) / (Bs * As * D0)) := by
    field_simp
    linear_combination (a * b * C0 * Ab * Db) * hs
  rw [key, hprod, ← h1] at h2
  exact mul_left_cancel₀ hR1 h2

end P2M_0c0389f7

open P2M_0c0389f7 in
theorem solution (L : ℕ) (odd : ℕ → Bool) (d : ℕ) (roots : ℕ → Finset ℂ) (k : ℕ)
    (hA1 : odd k ≠ odd (k + 1)) (hA2k : 2 ≤ k) (hA2d : k + 2 ≤ d)
    (hn : numOdd odd d < numEven odd d)
    (hR1 : roots (k - 1) = roots (k + 1)) (hreg : Regular L odd d roots) :
    (IsBAESolution L odd d roots ↔
        (IsBAESolution L (delGrading k odd) (d - 2) (delRoots k roots) ∧
          ∀ u ∈ roots (k - 1), bae L odd d roots (k - 1) u)) ∧
      energy odd d roots = energy (delGrading k odd) (d - 2) (delRoots k roots) := by
  have hs1 := sgn_succ odd k hA1
  have hss : sgn odd k * sgn odd k = 1 := sgn_mul_self odd k
  have hQ : ∀ v, Q d roots (k + 1) v = Q d roots (k - 1) v := by
    intro v; unfold Q
    rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, hR1]
  have hlam : ∀ v, lam L odd d (k + 1) v = lam L odd d k v := by
    intro v; unfold lam
    rw [if_neg (show ¬ k + 1 = 1 by omega), if_neg (show ¬ k + 1 = d by omega),
      if_neg (show ¬ k = 1 by omega), if_neg (show ¬ k = d by omega)]
  have e1 : k - 1 + 1 = k := by omega
  have e2 : k + 1 - 1 = k := by omega
  have e3 : k + 1 + 1 = k + 2 := by omega
  -- the type-k equations hold automatically
  have htypek : ∀ u ∈ roots k, bae L odd d roots k u := by
    intro u hu
    obtain ⟨r1, r2, r3, r4, r5⟩ := hreg k (by simp; omega) u hu
    rw [hlam] at r2
    rw [hQ] at r5
    unfold bae
    simp only [hs1, hlam, hQ]
    rw [← sub_eq_add_neg, sub_neg_eq_add]
    exact alg_k _ _ _ _ _ hss r1 r5 r3 r4
  -- the regularity data at a root of type k - 1 (= type k + 1)
  have hregkm1 : ∀ u ∈ roots (k - 1),
      lam L odd d (k - 1) u ≠ 0 ∧ lam L odd d k u ≠ 0 ∧
        Q d roots (k - 1 - 1) (u + sgn odd (k - 1)) ≠ 0 ∧
        Q d roots (k - 1) (u - sgn odd (k - 1)) ≠ 0 ∧ Q d roots k u ≠ 0 ∧
        lam L odd d (k + 2) u ≠ 0 ∧ Q d roots k (u - sgn odd k) ≠ 0 ∧
        Q d roots (k - 1) (u + sgn odd k) ≠ 0 ∧ Q d roots (k + 2) u ≠ 0 := by
    intro u hu
    obtain ⟨r1, r2, r3, r4, r5⟩ := hreg (k - 1) (by simp; omega) u hu
    obtain ⟨s1, s2, s3, s4, s5⟩ := hreg (k + 1) (by simp; omega) u (hR1 ▸ hu)
    rw [e1] at r2 r5
    rw [e3] at s2 s5
    rw [e2, hs1, ← sub_eq_add_neg] at s3
    rw [hQ, hs1, sub_neg_eq_add] at s4
    exact ⟨r1, r2, r3, r4, r5, s2, s3, s4, s5⟩
  -- normal forms of the type k - 1 and k + 1 equations
  have hkm1_iff : ∀ u, bae L odd d roots (k - 1) u ↔
      lam L odd d (k - 1) u / lam L odd d k u =
        -(sgn odd (k - 1) * sgn odd k) *
          (Q d roots (k - 1 - 1) u * Q d roots (k - 1) (u + sgn odd k) *
              Q d roots k (u - sgn odd k)) /
          (Q d roots (k - 1 - 1) (u + sgn odd (k - 1)) * Q d roots (k - 1) (u - sgn odd (k - 1)) *
              Q d roots k u) := by
    intro u
    unfold bae
    rw [e1]
  have hkp1_iff : ∀ u, bae L odd d roots (k + 1) u ↔
      lam L odd d k u / lam L odd d (k + 2) u =
        -(-sgn odd k * sgn odd (k + 2)) *
          (Q d roots k u * Q d roots (k - 1) (u + sgn odd (k + 2)) *
              Q d roots (k + 2) (u - sgn odd (k + 2))) /
          (Q d roots k (u - sgn odd k) * Q d roots (k - 1) (u + sgn odd k) *
              Q d roots (k + 2) u) := by
    intro u
    unfold bae
    rw [e2, e3, hs1, hlam]
    simp only [hQ]
    rw [← sub_eq_add_neg, sub_neg_eq_add]
  -- product: types k - 1 and k + 1 give the reduced type k - 1
  have hprod : ∀ u ∈ roots (k - 1), bae L odd d roots (k - 1) u →
      bae L odd d roots (k + 1) u →
      bae L (delGrading k odd) (d - 2) (delRoots k roots) (k - 1) u := by
    intro u hu h1 h3
    obtain ⟨r1, r2, r3, r4, r5, s2, s3, s4, s5⟩ := hregkm1 u hu
    rw [hkm1_iff] at h1
    rw [hkp1_iff] at h3
    rw [bae_del_km1 L k odd d roots hA2k hA1 hA2d]
    exact alg_prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hss r2 r5 s3 s4 r3 r4 s5 s2 h1 h3
  -- division: type k - 1 and the reduced type k - 1 give type k + 1
  have hdiv : ∀ u ∈ roots (k - 1), bae L odd d roots (k - 1) u →
      bae L (delGrading k odd) (d - 2) (delRoots k roots) (k - 1) u →
      bae L odd d roots (k + 1) u := by
    intro u hu h1 h2
    obtain ⟨r1, r2, r3, r4, r5, s2, s3, s4, s5⟩ := hregkm1 u hu
    rw [hkm1_iff] at h1
    rw [bae_del_km1 L k odd d roots hA2k hA1 hA2d] at h2
    rw [hkp1_iff]
    exact alg_div _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hss r2 r5 s3 s4 r3 r4 s5 s2 r1 h1 h2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro H
    refine ⟨?_, fun u hu => H (k - 1) (by simp; omega) u hu⟩
    intro j hj u hu
    rw [Finset.mem_Icc] at hj
    rcases lt_trichotomy (j + 1) k with h | h | h
    · rw [bae_del_lt L k odd d roots hA2k hA1 hA2d j h]
      have hu' : u ∈ roots j := by
        unfold delRoots at hu; rwa [if_pos (by omega)] at hu
      exact H j (by simp; omega) u hu'
    · have hj' : j = k - 1 := by omega
      subst hj'
      have hu' : u ∈ roots (k - 1) := by
        unfold delRoots at hu; rwa [if_pos (by omega)] at hu
      exact hprod u hu' (H (k - 1) (by simp; omega) u hu')
        (H (k + 1) (by simp; omega) u (hR1 ▸ hu'))
    · have hu' : u ∈ roots (j + 2) := by
        unfold delRoots at hu; rwa [if_neg (by omega)] at hu
      by_cases hjk : j = k
      · subst hjk
        rw [bae_del_k L j odd d roots hA2k hA1 hA2d hR1]
        exact H (j + 2) (by simp; omega) u hu'
      · rw [bae_del_ge L k odd d roots hA2k hA1 hA2d j (by omega)]
        exact H (j + 2) (by simp; omega) u hu'
  · rintro ⟨H', H2⟩ j hj u hu
    rw [Finset.mem_Icc] at hj
    by_cases hlt : j + 1 < k
    · have h := H' j (by simp; omega) u (by unfold delRoots; rwa [if_pos (by omega)])
      rwa [bae_del_lt L k odd d roots hA2k hA1 hA2d j hlt] at h
    by_cases hkm : j = k - 1
    · subst hkm; exact H2 u hu
    by_cases hk0 : j = k
    · subst hk0; exact htypek u hu
    by_cases hkp : j = k + 1
    · subst hkp
      have hu' : u ∈ roots (k - 1) := hR1 ▸ hu
      exact hdiv u hu' (H2 u hu')
        (H' (k - 1) (by simp; omega) u (by unfold delRoots; rwa [if_pos (by omega)]))
    · -- j ≥ k + 2
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      by_cases hj'k : j' = k
      · subst hj'k
        have h := H' j' (by simp; omega) u (by unfold delRoots; rwa [if_neg (by omega)])
        rwa [bae_del_k L j' odd d roots hA2k hA1 hA2d hR1] at h
      · have h := H' j' (by simp; omega) u (by unfold delRoots; rwa [if_neg (by omega)])
        rwa [bae_del_ge L k odd d roots hA2k hA1 hA2d j' (by omega)] at h
  · -- energy
    have f1 : delRoots k roots 1 = roots 1 := by
      unfold delRoots; rw [if_pos (by omega)]
    have f2 : sgn (delGrading k odd) 1 = sgn odd 1 := sgn_del_lt k odd 1 (by omega)
    have f3 : ∀ u, xvar (delGrading k odd) 1 u = xvar odd 1 u := by
      intro u; unfold xvar; rw [psum_del_lt k odd 1 (by omega)]
    have f4 : delRoots k roots (d - 2 - 1) = roots (d - 1) := by
      unfold delRoots
      by_cases h : d - 2 - 1 < k
      · rw [if_pos h]
        have : d - 2 - 1 = k - 1 := by omega
        rw [this, hR1]
        congr 1
        omega
      · rw [if_neg h]
        congr 1
        omega
    have f5 : sgn (delGrading k odd) (d - 2) = sgn odd d := by
      rw [sgn_del_ge k odd (d - 2) (by omega)]
      congr 1
      omega
    have f6 : ∀ u, xvar (delGrading k odd) (d - 2 - 1) u = xvar odd (d - 1) u := by
      intro u; unfold xvar
      rw [psum_del_ge k odd (by omega) hA1 (d - 2 - 1) (by omega)]
      have : d - 2 - 1 + 2 = d - 1 := by omega
      rw [this]
    unfold energy
    rw [f1, f2, f4, f5]
    simp only [f3, f6]
