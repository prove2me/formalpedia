-- Prove2me | solution 1 for GamblersFallacy.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:07:48.496177+00:00
-- url     : https://prove2.me/submissions/c0c3c903-3e1e-4cae-8d02-9366fc38ddbf

import Mathlib
import Definitions.hex_f0.hex_88.Def_GamblersFallacy_biasedEstimate

open GamblersFallacy

/-- **Theorem 2 (corrected: the `j = n` term) — the exact form of `p_j(n)`.**
S. Bi, L. He, C.-P. Teo, *Taming the Long Tail: The Gambler's Fallacy in Intermittent Demand
Management*, MSOM (2023), doi:10.1287/msom.2023.1217, Theorem 2, p.13 (proof EC.2.1,
pp.ec1–ec3): "The exact form of p_j(n) is given by
p_j(n) = Σ_{i=1}^{n−j} C(n − 1 − j, i − 1) p^i q^{n−1−i} (p + i)/(i + 1)."

For every horizon `n ≥ 1`, gap length `j ≥ 1` and `p ∈ [0, 1]`, with `q = 1 - p`,
`p_j(n) = Σ_{i=1}^{n−j} C(n−1−j, i−1) p^i q^{n−1−i} (p+i)/(i+1) + [j = n] p q^{n−1}`.

**Correction.** The printed sum misses the term `[j = n] p q^{n−1}` (the case of no arrival in
the periods `1, …, n − 1` and an arrival in period `n`, dropped as `i = 0` in EC.2.1).
Counterexample to the printed form: `n = 2`, `j = 2`, `p = 1/3` gives `p₂(2) = qp = 2/9`, while
the printed sum is empty. For `j > n` both sides are `0`.

**Formalization Note.** `p_j(n)` is `biasedEstimate n j p`, the expectation of the empirical
proportion over the `2ⁿ` Bernoulli paths. The sum ranges over `Finset.Icc 1 (n - j)`, empty for
`j ≥ n`; in it `n − 1 − j` and `n − 1 − i` never truncate. Endpoints `p ∈ {0, 1}` are included,
with Lean's `0 ^ 0 = 1`. -/
theorem solution (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    biasedEstimate n j p =
      (∑ i ∈ Finset.Icc 1 (n - j),
          ((n - 1 - j).choose (i - 1) : ℝ) * p ^ i * (1 - p) ^ (n - 1 - i) *
            ((p + (i : ℝ)) / ((i : ℝ) + 1))) +
        (if j = n then p * (1 - p) ^ (n - 1) else 0) := by
          obtain ⟨cnt, hcnt⟩ : ∃ cnt : (M : ℕ) → (Fin M → Bool) → ℕ,
              ∀ M z, cnt M z = ∑ k, if z k = true then 1 else 0 := ⟨_, fun _ _ => rfl⟩
          have hsplit : ∀ (M : ℕ) (H : (Fin (M+1) → Bool) → ℝ),
              ∑ y, H y = ∑ z : Fin M → Bool, (H (Fin.snoc z false) + H (Fin.snoc z true)) := by
            intro M H
            rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [add_comm]; rfl
          have hw : ∀ (M : ℕ) (z : Fin M → Bool) (b : Bool),
              pathWeight p (Fin.snoc z b : Fin (M+1) → Bool) = pathWeight p z * (if b then p else 1 - p) := by
            intro M z b
            simp [pathWeight, Fin.prod_univ_castSucc]
          have hc : ∀ (M : ℕ) (z : Fin M → Bool) (b : Bool),
              cnt (M+1) (Fin.snoc z b) = cnt M z + (if b then 1 else 0) := by
            intro M z b
            rw [hcnt, hcnt, Fin.sum_univ_castSucc]
            simp
          have harr : ∀ (M : ℕ) (z : Fin M → Bool) (b : Bool) (t : ℕ), t ≤ M →
              arrival (Fin.snoc z b : Fin (M+1) → Bool) t = arrival z t := by
            intro M z b t ht
            unfold arrival
            by_cases h0 : t = 0
            · simp [h0]
            · simp only [h0, dite_false, ht, dite_true, show t ≤ M + 1 by omega]
              simp [Fin.snoc, show t - 1 < M by omega]
          have harrl : ∀ (M : ℕ) (z : Fin M → Bool) (b : Bool),
              arrival (Fin.snoc z b : Fin (M+1) → Bool) (M+1) = b := by
            intro M z b
            simp [arrival, Fin.snoc]
          obtain ⟨B, hB⟩ : ∃ B : ℕ → (ℕ → ℝ) → ℝ,
              ∀ M h, B M h = ∑ y : Fin M → Bool, pathWeight p y * h (cnt M y) := ⟨_, fun _ _ => rfl⟩
          have hBrec : ∀ M h, B (M+1) h = (1-p) * B M h + p * B M (fun i => h (i+1)) := by
            intro M h
            rw [hB, hB, hB, hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hw, hw, hc, hc]
            simp only [Bool.false_eq_true, if_false, if_true, add_zero]
            ring
          have hB0 : ∀ h, B 0 h = h 0 := by
            intro h
            rw [hB, Fintype.sum_unique]
            simp [pathWeight, hcnt]
          have hBlin : ∀ M (h1 h2 : ℕ → ℝ) (a : ℝ), B M (fun i => h1 i + a * h2 i) = B M h1 + a * B M h2 := by
            intro M h1 h2 a
            rw [hB, hB, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            ring
          have hBin : ∀ M h, B M h = ∑ k ∈ Finset.range (M+1),
              (M.choose k : ℝ) * p ^ k * (1-p) ^ (M-k) * h k := by
            intro M
            induction M with
            | zero => intro h; simp [hB0]
            | succ M ih =>
              intro h
              rw [hBrec, ih, ih, Finset.sum_range_succ' _ (M+1)]
              simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
              rw [Finset.sum_range_succ (fun k => (M.choose (k+1) : ℝ) * _ * _ * _), Nat.choose_succ_self,
                Finset.sum_range_succ' (fun k => (M.choose k : ℝ) * _ * _ * _) M, mul_add, Finset.mul_sum, Finset.mul_sum]
              have e1 : ∀ k ∈ Finset.range M, (M.choose (k+1) : ℝ) * p ^ (k+1) * (1-p) ^ (M + 1 - (k+1)) * h (k+1)
                  = (1-p) * ((M.choose (k+1) : ℝ) * p ^ (k+1) * (1-p) ^ (M - (k+1)) * h (k+1)) := by
                intro k hk
                rw [Finset.mem_range] at hk
                rw [show M + 1 - (k+1) = (M - (k+1)) + 1 by omega, pow_succ]; ring
              have e2 : ∀ k ∈ Finset.range (M+1), (M.choose k : ℝ) * p ^ (k+1) * (1-p) ^ (M + 1 - (k+1)) * h (k+1)
                  = p * ((M.choose k : ℝ) * p ^ k * (1-p) ^ (M - k) * h (k+1)) := by
                intro k hk
                rw [show M + 1 - (k+1) = M - k by omega, pow_succ]; ring
              rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
              simp only [Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, pow_zero,
                Nat.sub_zero, one_mul, pow_succ]
              ring
          open scoped Classical in obtain ⟨E, hE⟩ : ∃ E : (m : ℕ) → (Fin m → Bool) → ℕ → ℝ, ∀ (m : ℕ) (z : Fin m → Bool) (j : ℕ), E m z j =
              if (j ≤ m+1 ∧ arrival z (m+1-j) = true ∧ ∀ k : ℕ, k ∈ Finset.Ioo (m+1-j) (m+1) → arrival z k = false)
              then 1 else 0 := ⟨_, fun _ _ _ => rfl⟩
          have hE0 : ∀ (z : Fin 0 → Bool) j, E 0 z (j+1) = if j = 0 then 1 else 0 := by
            intro z j
            rw [hE]
            rcases Nat.eq_zero_or_pos j with h | h
            · subst h; simp only [↓reduceIte]; split_ifs with hc
              · rfl
              · exfalso; apply hc; refine ⟨by omega, by simp [arrival], fun k hk => ?_⟩
                exact absurd (Finset.mem_Ioo.1 hk) (by omega)
            · simp [show ¬ j = 0 by omega, show ¬ j + 1 ≤ 1 by omega]
          have hE1 : ∀ M (z : Fin M → Bool) b, E (M+1) (Fin.snoc z b) 1 = if b then 1 else 0 := by
            intro M z b
            rw [hE]
            simp only [le_add_iff_nonneg_left, zero_le, true_and, Nat.add_sub_cancel, harrl]
            have : Finset.Ioo (M+1) (M+1+1) = ∅ := by ext; simp
            simp [this]
          have hEs : ∀ M (z : Fin M → Bool) b j, 1 ≤ j →
              E (M+1) (Fin.snoc z b) (j+1) = (if b then 0 else 1) * E M z j := by
            intro M z b j hj
            rw [hE, hE]
            by_cases hjm : j ≤ M + 1
            · rw [show M + 1 + 1 - (j+1) = M + 1 - j by omega, harr _ _ _ _ (by omega)]
              have key : (∀ k ∈ Finset.Ioo (M+1-j) (M+1+1), arrival (Fin.snoc z b : Fin (M+1) → Bool) k = false) ↔
                  (b = false ∧ ∀ k ∈ Finset.Ioo (M+1-j) (M+1), arrival z k = false) := by
                constructor
                · intro H
                  refine ⟨?_, fun k hk => ?_⟩
                  · rw [← harrl M z b]; exact H _ (by simp; omega)
                  · simp at hk
                    rw [← harr M z b k (by omega)]; exact H _ (by simp; omega)
                · rintro ⟨hb, H⟩ k hk
                  simp at hk
                  by_cases hkm : k = M + 1
                  · subst hkm; rw [harrl]; exact hb
                  · rw [harr M z b k (by omega)]; exact H _ (by simp; omega)
              by_cases hb : b = true
              · have : ¬ (j + 1 ≤ M+1+1 ∧ arrival z (M+1-j) = true ∧
                    ∀ k ∈ Finset.Ioo (M+1-j) (M+1+1), arrival (Fin.snoc z b : Fin (M+1) → Bool) k = false) := by
                  rintro ⟨_, _, H⟩
                  have := (key.1 H).1
                  simp_all
                rw [if_neg this]; simp [hb]
              · have hb' : b = false := by simpa using hb
                rw [if_neg hb, one_mul]
                by_cases hA : (arrival z (M+1-j) = true ∧ ∀ k ∈ Finset.Ioo (M+1-j) (M+1), arrival z k = false)
                · rw [if_pos ⟨by omega, hA.1, key.2 ⟨hb', hA.2⟩⟩, if_pos ⟨hjm, hA⟩]
                · rw [if_neg (fun h => hA ⟨h.2.1, (key.1 h.2.2).2⟩), if_neg (fun h => hA h.2)]
            · simp [show ¬ j + 1 ≤ M + 1 + 1 by omega, hjm]
          have hPsi : ∀ j, 1 ≤ j → ∀ m (g : ℕ → ℝ),
              ∑ z : Fin m → Bool, pathWeight p z * E m z j * g (cnt m z) =
                if j ≤ m then p * (1-p)^(j-1) * B (m-j) (fun i => g (i+1))
                else if j = m+1 then (1-p)^m * g 0 else 0 := by
            intro j hj
            induction j, hj using Nat.le_induction with
            | base =>
              intro m g
              cases m with
              | zero =>
                rw [Fintype.sum_unique, hE0]
                simp [pathWeight, hcnt]
              | succ M =>
                rw [hsplit]
                simp only [hE1, hw, hc, if_pos (show 1 ≤ M + 1 by omega), Nat.sub_self, pow_zero,
                  Nat.add_sub_cancel, hB, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                simp
                ring
            | succ j hj ih =>
              intro m g
              cases m with
              | zero =>
                rw [Fintype.sum_unique, hE0]
                simp [show j ≠ 0 by omega]
              | succ M =>
                rw [hsplit]
                simp only [hEs _ _ _ _ hj, hw, hc]
                simp only [Bool.false_eq_true, if_false, if_true, add_zero, zero_mul, mul_zero, one_mul]
                have := ih M g
                have e : ∀ z : Fin M → Bool, pathWeight p z * (1 - p) * E M z j * g (cnt M z) =
                    (1-p) * (pathWeight p z * E M z j * g (cnt M z)) := fun z => by ring
                simp only [e, ← Finset.mul_sum, this]
                by_cases h1 : j ≤ M
                · rw [if_pos h1, if_pos (show j + 1 ≤ M + 1 by omega), show M + 1 - (j+1) = M - j by omega,
                    show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
                  ring
                · rw [if_neg h1, if_neg (show ¬ j + 1 ≤ M + 1 by omega)]
                  by_cases h2 : j = M + 1
                  · rw [if_pos h2, if_pos (show j + 1 = M + 1 + 1 by omega)]; ring
                  · rw [if_neg h2, if_neg (show ¬ j + 1 = M + 1 + 1 by omega)]; ring
          obtain ⟨N, hN⟩ : ∃ N : (m : ℕ) → (Fin m → Bool) → ℝ, ∀ m z,
              N m z = (((Finset.range m).filter fun t => gapAt z j t = true).card : ℝ) := ⟨_, fun _ _ => rfl⟩
          have hNsum : ∀ m z, N m z = ∑ t ∈ Finset.range m, if gapAt z j t = true then (1:ℝ) else 0 := by
            intro m z
            rw [hN, Finset.card_filter]; push_cast; rfl
          have hgapt : ∀ M (z : Fin M → Bool) b t,
              (if gapAt (Fin.snoc z b : Fin (M+1) → Bool) j t = true then (1:ℝ) else 0) =
                (if gapAt z j t = true then 1 else 0) +
                  if t = M + 1 - j then (if b then 1 else 0) * E M z j else 0 := by
            intro M z b t
            rcases lt_trichotomy (t + j) (M + 1) with h | h | h
            · have hne : t ≠ M + 1 - j := by omega
              have hiff : (∀ k ∈ Finset.Ioo t (t+j), arrival (Fin.snoc z b : Fin (M+1) → Bool) k = false) ↔
                  (∀ k ∈ Finset.Ioo t (t+j), arrival z k = false) := by
                constructor
                · intro H k hk
                  have hk' := Finset.mem_Ioo.1 hk
                  rw [← harr M z b k (by omega)]; exact H k hk
                · intro H k hk
                  have hk' := Finset.mem_Ioo.1 hk
                  rw [harr M z b k (by omega)]; exact H k hk
              have : gapAt (Fin.snoc z b : Fin (M+1) → Bool) j t = gapAt z j t := by
                simp only [gapAt, harr M z b t (by omega), harr M z b (t+j) (by omega), hiff,
                  show t + j ≤ M + 1 by omega, show t + j ≤ M by omega]
              rw [this, if_neg hne, add_zero]
            · have ht : t = M + 1 - j := by omega
              have hz : gapAt z j t = false := by simp [gapAt, show ¬ t + j ≤ M by omega]
              have hiff : (∀ k ∈ Finset.Ioo t (M+1), arrival (Fin.snoc z b : Fin (M+1) → Bool) k = false) ↔
                  (∀ k ∈ Finset.Ioo t (M+1), arrival z k = false) := by
                constructor
                · intro H k hk
                  have hk' := Finset.mem_Ioo.1 hk
                  rw [← harr M z b k (by omega)]; exact H k hk
                · intro H k hk
                  have hk' := Finset.mem_Ioo.1 hk
                  rw [harr M z b k (by omega)]; exact H k hk
              rw [hz, if_pos ht, hE, ← ht]
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              have hgw : gapAt (Fin.snoc z b : Fin (M+1) → Bool) j t = true ↔
                  (arrival z t = true ∧ b = true ∧ ∀ k ∈ Finset.Ioo t (M+1), arrival z k = false) := by
                simp only [gapAt, harr M z b t (by omega), h, harrl, hiff, le_refl, decide_true, Bool.and_true,
                  Bool.and_eq_true, decide_eq_true_eq]
                tauto
              by_cases hA : (arrival z t = true ∧ ∀ k ∈ Finset.Ioo t (M+1), arrival z k = false)
              · cases b
                · rw [if_neg (show ¬ (gapAt (Fin.snoc z false : Fin (M+1) → Bool) j t = true) by rw [hgw]; simp)]
                  simp
                · rw [if_pos (hgw.2 ⟨hA.1, rfl, hA.2⟩), if_pos (show j ≤ M + 1 ∧ arrival z t = true ∧
                    ∀ k ∈ Finset.Ioo t (M+1), arrival z k = false from ⟨by omega, hA⟩)]; simp
              · rw [if_neg (fun h' => hA ⟨(hgw.1 h').1, (hgw.1 h').2.2⟩), if_neg (show ¬ (j ≤ M + 1 ∧
                    arrival z t = true ∧ ∀ k ∈ Finset.Ioo t (M+1), arrival z k = false) from fun h' => hA h'.2)]
                simp
            · have hz : gapAt z j t = false := by simp [gapAt, show ¬ t + j ≤ M by omega]
              have hw' : gapAt (Fin.snoc z b : Fin (M+1) → Bool) j t = false := by
                simp [gapAt, show ¬ t + j ≤ M + 1 by omega]
              rw [hz, hw']
              by_cases ht : t = M + 1 - j
              · rw [if_pos ht, hE]
                have : ¬ (j ≤ M + 1) := by omega
                simp [this]
              · rw [if_neg ht]; simp
          have hNrec : ∀ M (z : Fin M → Bool) b,
              N (M+1) (Fin.snoc z b) = N M z + (if b then 1 else 0) * E M z j := by
            intro M z b
            rw [hNsum, hNsum, Finset.sum_congr rfl (fun t _ => hgapt M z b t), Finset.sum_add_distrib,
              Finset.sum_ite_eq', if_pos (by simp; omega), Finset.sum_range_succ]
            simp [gapAt, show ¬ M + j ≤ M by omega]
          obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → (ℕ → ℝ) → ℝ, ∀ m g,
              Φ m g = ∑ z : Fin m → Bool, pathWeight p z * N m z * g (cnt m z) := ⟨_, fun _ _ => rfl⟩
          have hPhi0 : ∀ m g, m < j → Φ m g = 0 := by
            intro m g hm
            rw [hΦ]
            refine Finset.sum_eq_zero fun z _ => ?_
            rw [hNsum, Finset.sum_eq_zero (fun t ht => by
              simp [gapAt, show ¬ t + j ≤ m by simp at ht; omega])]
            simp
          have hPhirec : ∀ m g, Φ (m+1) g = (1-p) * Φ m g + p * Φ m (fun i => g (i+1)) +
              p * ∑ z : Fin m → Bool, pathWeight p z * E m z j * g (cnt m z + 1) := by
            intro m g
            rw [hΦ, hΦ, hΦ, hsplit, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hw, hw, hc, hc, hNrec, hNrec]
            simp only [Bool.false_eq_true, if_false, if_true, add_zero, zero_mul]
            ring
          have hPhi : ∀ M g, Φ (j + M) g = p * (1-p)^(j-1) * B M (fun i => ((i:ℝ)+1) * g (i+1)) := by
            intro M
            induction M with
            | zero =>
              intro g
              have := hPhirec (j-1) g
              have h2 := hPsi j hj (j-1) (fun i => g (i+1))
              beta_reduce at h2
              rw [show j - 1 + 1 = j by omega, hPhi0 (j-1) g (by omega), hPhi0 (j-1) _ (by omega),
                h2, if_neg (show ¬ j ≤ j - 1 by omega), if_pos (show j = j - 1 + 1 by omega)] at this
              rw [add_zero, this, hB0]
              simp; ring
            | succ M ih =>
              intro g
              have h2 := hPsi j hj (j+M) (fun i => g (i+1))
              beta_reduce at h2
              rw [← add_assoc, hPhirec, ih, ih, h2, if_pos (show j ≤ j + M by omega),
                show j + M - j = M by omega, hBrec]
              have : (fun i : ℕ => ((((i+1 : ℕ)) : ℝ) + 1) * g (i + 1 + 1)) =
                  (fun i : ℕ => (((i : ℕ) : ℝ) + 1) * g (i + 1 + 1) + 1 * g (i + 1 + 1)) := by
                funext i; push_cast; ring
              rw [this, hBlin]
              ring
          have hD : ∀ m (z : Fin m → Bool) b,
              ((((Finset.range (m+1)).filter fun t => arrival (Fin.snoc z b : Fin (m+1) → Bool) t = true).card : ℕ) : ℝ)
                = (cnt m z : ℝ) + 1 := by
            intro m z b
            rw [Finset.card_filter, Finset.sum_range_succ']
            have e : ∀ t ∈ Finset.range m, (if arrival (Fin.snoc z b : Fin (m+1) → Bool) (t+1) = true then 1 else 0)
                = (if arrival z (t+1) = true then 1 else 0 : ℕ) := by
              intro t ht
              rw [Finset.mem_range] at ht
              rw [harr m z b (t+1) (by omega)]
            rw [Finset.sum_congr rfl e, Finset.sum_range, hcnt]
            have e2 : ∀ k : Fin m, arrival z ((k : ℕ) + 1) = z k := by
              intro k
              simp [arrival, show (k:ℕ) + 1 ≤ m from k.isLt]
            simp only [e2]
            simp [arrival]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hmain : biasedEstimate (m+1) j p = Φ m (fun i => 1 / ((i:ℝ) + 1)) +
              p * ∑ z : Fin m → Bool, pathWeight p z * E m z j * (1 / ((cnt m z : ℝ) + 1)) := by
            rw [biasedEstimate, hsplit, hΦ, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [empiricalGap]
            rw [← hN, ← hN, hD, hD, hw, hw, hNrec, hNrec]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
            push_cast
            field_simp
            ring
          rw [hmain]
          rcases lt_trichotomy j (m+1) with hjm | hjm | hjm
          · have hjm' : j ≤ m := by omega
            have h1 := hPhi (m - j) (fun i => 1 / ((i:ℝ) + 1))
            rw [show j + (m - j) = m by omega] at h1
            have h2 := hPsi j hj m (fun i => 1 / ((i:ℝ) + 1))
            beta_reduce at h2
            rw [h1, h2, if_pos hjm', if_neg (show j ≠ m + 1 by omega), hBin, hBin, add_zero,
              ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, show m + 1 - j + 1 - 1 = m - j + 1 by omega,
              Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [show m + 1 - 1 - j = m - j by omega, show 1 + k - 1 = k by omega,
              show m + 1 - 1 - (1 + k) = (j - 1) + (m - j - k) by omega, pow_add, pow_add]
            push_cast
            field_simp
            ring
          · have h2 := hPsi j hj m (fun i => 1 / ((i:ℝ) + 1))
            beta_reduce at h2
            rw [hPhi0 m _ (by omega), h2, if_neg (show ¬ j ≤ m by omega), if_pos hjm, if_pos hjm,
              show m + 1 - j = 0 by omega]
            simp
          · have h2 := hPsi j hj m (fun i => 1 / ((i:ℝ) + 1))
            beta_reduce at h2
            rw [hPhi0 m _ (by omega), h2, if_neg (show ¬ j ≤ m by omega), if_neg (show j ≠ m + 1 by omega),
              if_neg (show j ≠ m + 1 by omega), show m + 1 - j = 0 by omega]
            simp
