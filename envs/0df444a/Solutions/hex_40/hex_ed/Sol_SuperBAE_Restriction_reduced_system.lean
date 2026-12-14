-- Prove2me | solution 1 for SuperBAE.Restriction.reduced_system
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:49:06.253831+00:00
-- url     : https://prove2.me/submissions/79a46c73-9e96-4a16-8185-5288b696669f

import Mathlib
import Definitions.hex_f7.hex_e2.Def_SuperBAE_Restriction_Model

open SuperBAE.Restriction

namespace P2M_40ed4cc6

open SuperBAE.Restriction

def phi (k j : ℕ) : ℕ := if j < k then j else j + 2

lemma delGrading_eq (k : ℕ) (odd : ℕ → Bool) (j : ℕ) :
    delGrading k odd j = odd (phi k j) := by
  unfold delGrading phi; split_ifs <;> rfl

lemma sgn_del (k : ℕ) (odd : ℕ → Bool) (j : ℕ) :
    sgn (delGrading k odd) j = sgn odd (phi k j) := by
  unfold sgn; rw [delGrading_eq]

lemma sum_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k d : ℕ) (hk : 1 ≤ k)
    (hd : k + 2 ≤ d) :
    ∑ i ∈ Finset.Icc 1 (d - 2), f (phi k i) + (f k + f (k + 1)) =
      ∑ i ∈ Finset.Icc 1 d, f i := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc]
  rw [← Finset.sum_Ico_consecutive _ hk (show k ≤ d - 2 + 1 by omega)]
  rw [← Finset.sum_Ico_consecutive _ hk (show k ≤ d + 1 by omega)]
  rw [← Finset.sum_Ico_consecutive _ (show k ≤ k + 2 by omega) (show k + 2 ≤ d + 1 by omega)]
  have h1 : ∑ i ∈ Finset.Ico 1 k, f (phi k i) = ∑ i ∈ Finset.Ico 1 k, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    unfold phi; rw [if_pos hi.2]
  have h2 : ∑ i ∈ Finset.Ico k (d - 2 + 1), f (phi k i) =
      ∑ i ∈ Finset.Ico (k + 2) (d + 1), f i := by
    rw [show d + 1 = d - 2 + 1 + 2 by omega, ← Finset.sum_Ico_add']
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    unfold phi; rw [if_neg (by omega)]
  have h3 : ∑ i ∈ Finset.Ico k (k + 2), f i = f k + f (k + 1) := by
    rw [show k + 2 = k + 1 + 1 from rfl, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]
  rw [h1, h2, h3]
  abel

lemma Q_del (d : ℕ) (roots : ℕ → Finset ℂ) (k : ℕ) (hk : 1 ≤ k) (hd : k + 2 ≤ d) (j : ℕ)
    (u : ℂ) : Q (d - 2) (delRoots k roots) j u = Q d roots (phi k j) u := by
  unfold Q delRoots phi
  split_ifs <;> first | rfl | omega

lemma nLoop_del (k : ℕ) (odd : ℕ → Bool) (d : ℕ) (hA1 : odd k ≠ odd (k + 1)) (hk : 1 ≤ k)
    (hd : k + 2 ≤ d) : nLoop (delGrading k odd) (d - 2) = nLoop odd d := by
  have h := sum_split (sgn odd) k d hk hd
  have h0 : sgn odd k + sgn odd (k + 1) = 0 := by
    unfold sgn
    cases h1 : odd k <;> cases h2 : odd (k + 1) <;> simp_all
  unfold nLoop
  simp only [sgn_del]
  rw [← h, h0, add_zero]

lemma numEven_del (k : ℕ) (odd : ℕ → Bool) (d : ℕ) (hA1 : odd k ≠ odd (k + 1)) (hk : 1 ≤ k)
    (hd : k + 2 ≤ d) : numEven (delGrading k odd) (d - 2) = numEven odd d - 1 := by
  have h := sum_split (fun j => if odd j = false then 1 else 0) k d hk hd
  have h0 : ((if odd k = false then 1 else 0) + (if odd (k + 1) = false then 1 else 0) : ℕ)
      = 1 := by
    cases h1 : odd k <;> cases h2 : odd (k + 1) <;> simp_all
  unfold numEven
  rw [Finset.card_filter, Finset.card_filter]
  simp only [delGrading_eq]
  try simp only at h
  rw [h0] at h
  omega

lemma numOdd_del (k : ℕ) (odd : ℕ → Bool) (d : ℕ) (hA1 : odd k ≠ odd (k + 1)) (hk : 1 ≤ k)
    (hd : k + 2 ≤ d) : numOdd (delGrading k odd) (d - 2) = numOdd odd d - 1 := by
  have h := sum_split (fun j => if odd j = true then 1 else 0) k d hk hd
  have h0 : ((if odd k = true then 1 else 0) + (if odd (k + 1) = true then 1 else 0) : ℕ)
      = 1 := by
    cases h1 : odd k <;> cases h2 : odd (k + 1) <;> simp_all
  unfold numOdd
  rw [Finset.card_filter, Finset.card_filter]
  simp only [delGrading_eq]
  try simp only at h
  rw [h0] at h
  omega

lemma lam_del (L : ℕ) (odd : ℕ → Bool) (d k : ℕ) (hA1 : odd k ≠ odd (k + 1)) (hk : 2 ≤ k)
    (hd : k + 2 ≤ d) (j : ℕ) (u : ℂ) :
    lam L (delGrading k odd) (d - 2) j u = lam L odd d (phi k j) u := by
  have hn := nLoop_del k odd d hA1 (by omega) hd
  have h1 : phi k 1 = 1 := by unfold phi; split_ifs <;> omega
  have h2 : phi k (d - 2) = d := by unfold phi; split_ifs <;> omega
  unfold lam
  simp only [hn, sgn_del]
  rw [h1, h2]
  unfold phi
  split_ifs <;> first | rfl | omega

lemma sgn_cases (odd : ℕ → Bool) (i : ℕ) : sgn odd i = 1 ∨ sgn odd i = -1 := by
  unfold sgn; split_ifs <;> simp

lemma alg (A B s t N D : ℂ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    A / B = -(s * t) * N / D ↔ s * A / (t * B) = -(N / D) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [neg_div, div_neg]

end P2M_40ed4cc6

theorem solution (L : ℕ) (odd : ℕ → Bool) (d : ℕ) (roots : ℕ → Finset ℂ) (k : ℕ)
    (hA1 : odd k ≠ odd (k + 1)) (hA2k : 2 ≤ k) (hA2d : k + 2 ≤ d)
    (hn : numOdd odd d < numEven odd d)
    (hR1 : roots (k - 1) = roots (k + 1)) :
    (numEven (delGrading k odd) (d - 2) = numEven odd d - 1 ∧
        numOdd (delGrading k odd) (d - 2) = numOdd odd d - 1 ∧
        nLoop (delGrading k odd) (d - 2) = nLoop odd d) ∧
      (∀ u ∈ roots (k - 1),
        bae L (delGrading k odd) (d - 2) (delRoots k roots) (k - 1) u ↔
          eq4_6 L odd d roots k u) ∧
      (∀ i ∈ Finset.Icc 1 (d - 3), i ≠ k - 1 → ∀ u : ℂ,
        bae L (delGrading k odd) (d - 2) (delRoots k roots) i u ↔
          bae L odd d roots (if i < k then i else i + 2) u) := by
  have hlam := P2M_40ed4cc6.lam_del L odd d k hA1 hA2k hA2d
  have hQ := P2M_40ed4cc6.Q_del d roots k (by omega) hA2d
  refine ⟨⟨P2M_40ed4cc6.numEven_del k odd d hA1 (by omega) hA2d,
    P2M_40ed4cc6.numOdd_del k odd d hA1 (by omega) hA2d,
    P2M_40ed4cc6.nLoop_del k odd d hA1 (by omega) hA2d⟩, ?_, ?_⟩
  · intro u _
    unfold bae eq4_6
    simp only [hlam, hQ, P2M_40ed4cc6.sgn_del]
    have e1 : P2M_40ed4cc6.phi k (k - 1) = k - 1 := by
      unfold P2M_40ed4cc6.phi; split_ifs <;> omega
    have e2 : P2M_40ed4cc6.phi k (k - 1 + 1) = k + 2 := by
      unfold P2M_40ed4cc6.phi; split_ifs <;> omega
    have e3 : P2M_40ed4cc6.phi k (k - 1 - 1) = k - 2 := by
      unfold P2M_40ed4cc6.phi; split_ifs <;> omega
    rw [e1, e2, e3]
    exact P2M_40ed4cc6.alg _ _ _ _ _ _ (P2M_40ed4cc6.sgn_cases _ _)
      (P2M_40ed4cc6.sgn_cases _ _)
  · intro i hi hik u
    rw [Finset.mem_Icc] at hi
    rw [show (if i < k then i else i + 2) = P2M_40ed4cc6.phi k i from rfl]
    unfold bae
    simp only [hlam, hQ, P2M_40ed4cc6.sgn_del]
    have e1 : P2M_40ed4cc6.phi k (i + 1) = P2M_40ed4cc6.phi k i + 1 := by
      unfold P2M_40ed4cc6.phi; split_ifs <;> omega
    have e2 : ∀ v, Q d roots (P2M_40ed4cc6.phi k (i - 1)) v =
        Q d roots (P2M_40ed4cc6.phi k i - 1) v := by
      intro v
      by_cases hik' : i = k
      · have h1 : P2M_40ed4cc6.phi k (i - 1) = k - 1 := by
          unfold P2M_40ed4cc6.phi; split_ifs <;> omega
        have h2 : P2M_40ed4cc6.phi k i - 1 = k + 1 := by
          unfold P2M_40ed4cc6.phi; split_ifs <;> omega
        rw [h1, h2]
        unfold Q
        rw [hR1, if_pos (by omega), if_pos (by omega)]
      · have h1 : P2M_40ed4cc6.phi k (i - 1) = P2M_40ed4cc6.phi k i - 1 := by
          unfold P2M_40ed4cc6.phi; split_ifs <;> omega
        rw [h1]
    rw [e1]
    simp only [e2]

