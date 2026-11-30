-- Prove2me | solution 1 for MultAddExt.Multiplicative.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-27T11:48:43.522947+00:00
-- url     : https://prove2.me/submissions/a314ca72-5099-4039-8922-859a35f77fe2

import Mathlib
import Definitions.hex_ef.hex_a3.Def_MultAddExt_Multiplicative_FinDist

set_option autoImplicit false

open MultAddExt MultAddExt.Multiplicative
open Classical

/-!
## Outline of Lemma 4.5 (density bounds from statistical distance)

Split the pointwise deviation `P w - 1/M` into a negative part
`N = ∑_{w : P w < 1/M} (1/M - P w)` and a positive part
`S = ∑_{w : 1/M < P w} (P w - 1/M)`. Since `∑ P = 1 = ∑ (1/M)`,
the two parts are equal and each equals `statDist(P, U)`. Each tail set
lies inside the respective part, and on it every point contributes at
least `λ/M`; summing gives `statDist ≥ (λ/M) · |tail|`, so dividing by
`λ/M > 0` yields `|tail|/M ≤ statDist/λ ≤ ε/λ`.
-/

/-- `IsDist P` implies `Ω` is not empty, so its cardinality is positive. -/
lemma hMpos_of_IsDist {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : IsDist P) :
    0 < (Fintype.card Ω : ℝ) := by
  rw [Nat.cast_pos, Fintype.card_pos_iff]
  by_contra h
  exact zero_ne_one ((by rw [Finset.eq_empty_of_forall_notMem
    (fun (a : Ω) _ => h ⟨a⟩ : ∀ x, x ∉ (Finset.univ : Finset Ω)), Finset.sum_empty] :
    (∑ a : Ω, P a) = 0).symm.trans hP.2)

namespace P2MHole01_d7bc8f3c
universe u_1
theorem solution {Ω : Type u_1} [inst : Fintype Ω] (P : Ω → ℝ) (hP : IsDist P) :
  statDist P (uniform Ω) =
    ∑ w : Ω, if P w < (1 : ℝ) / ↑(Fintype.card Ω) then (1 : ℝ) / ↑(Fintype.card Ω) - P w else (0 : ℝ) := by
  set c : ℝ := (1 : ℝ) / (Fintype.card Ω : ℝ) with hc
  have hMpos : 0 < (Fintype.card Ω : ℝ) := hMpos_of_IsDist P hP
  have hsumc : ∑ w : Ω, c = 1 := by
    dsimp [c]
    simp [nsmul_eq_mul]
    exact div_self (ne_of_gt hMpos)
  let negw : Ω → ℝ := fun w => if P w < c then c - P w else 0
  let posw : Ω → ℝ := fun w => if P w < c then 0 else P w - c
  have hpterm (w : Ω) : |P w - c| = negw w + posw w := by
    dsimp [negw, posw]
    split_ifs with hlt
    · rw [abs_of_neg (sub_lt_zero.2 hlt)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]
      ring
  have hsubterm (w : Ω) : posw w - negw w = P w - c := by
    dsimp [negw, posw]
    split_ifs <;> ring
  have hsumzero : ∑ w : Ω, (P w - c) = 0 := by
    rw [Finset.sum_sub_distrib, hP.2, hsumc]
    ring
  have hsumdiff : ∑ w : Ω, posw w - ∑ w : Ω, negw w = 0 := by
    rw [←Finset.sum_sub_distrib, Finset.sum_congr rfl (fun w _ => hsubterm w), hsumzero]
  have heqsum : ∑ w : Ω, posw w = ∑ w : Ω, negw w := by
    linarith [hsumdiff]
  have hsumabs : ∑ w : Ω, |P w - c| = ∑ w : Ω, (negw w + posw w) := by
    rw [Finset.sum_congr rfl (fun w _ => hpterm w)]
  have h2s : ∑ w : Ω, |P w - c| = 2 * ∑ w : Ω, negw w := by
    rw [hsumabs, Finset.sum_add_distrib, heqsum]
    ring
  show (∑ w : Ω, |P w - c|) / 2 = ∑ w : Ω, negw w
  rw [h2s]
  ring
end P2MHole01_d7bc8f3c

/-- The statistical distance of a distribution to uniform is the sum of the
negative part of the pointwise deviation (using `∑ P = 1`). -/
-- riskiest
lemma statDist_neg_part {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : IsDist P) :
    statDist P (uniform Ω) =
      ∑ w : Ω, (if P w < 1 / (Fintype.card Ω : ℝ) then 1 / (Fintype.card Ω : ℝ) - P w else 0) := by
  (first | exact P2MHole01_d7bc8f3c.solution P hP | (apply P2MHole01_d7bc8f3c.solution <;> assumption))

namespace P2MHole02_acaab215
universe u_1
theorem solution {Ω : Type u_1} [inst : Fintype Ω] (P : Ω → ℝ) (hP : IsDist P) :
  statDist P (uniform Ω) =
    ∑ w : Ω, if (1 : ℝ) / ↑(Fintype.card Ω) < P w then P w - (1 : ℝ) / ↑(Fintype.card Ω) else (0 : ℝ) := by
  -- m = 1/M, the uniform mass; S = the target (sum of the positive part)
  let m := (1 : ℝ) / (Fintype.card Ω : ℝ)
  let S := (∑ w : Ω, if m < P w then P w - m else (0 : ℝ))
  -- N = sum of the negative part
  let N := (∑ w : Ω, (max (m - P w) 0))
  -- M > 0 (Ω is nonempty: a distribution sums to 1)
  have hm0 : 0 < (Fintype.card Ω : ℝ) := hMpos_of_IsDist P hP
  -- ∑ (P w - m) = 1 - M * (1/M) = 0
  have hsum0 : (∑ w : Ω, (P w - m)) = 0 := by
    rw [Finset.sum_sub_distrib, hP.2, Finset.sum_const, nsmul_eq_mul]
    -- now: 1 - (Finset.univ.card : ℝ) * m = 0
    rw [show m = (1 : ℝ) / (Fintype.card Ω : ℝ) from rfl]
    have hc : ((Finset.univ : Finset Ω).card : ℝ) = (Fintype.card Ω : ℝ) := by
      rw [Finset.card_univ]
    rw [hc]
    field_simp [hm0.ne']
    ring
  -- pointwise: max (P w - m) 0 is exactly the positive part
  have hmaxp (w : Ω) : (max (P w - m) 0) = (if m < P w then P w - m else 0) := by
    by_cases h : m < P w
    · rw [if_pos h, max_eq_left (sub_nonneg.mpr (le_of_lt h))]
    · rw [if_neg h, max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
  -- pointwise: |P w - m| is the positive part plus the negative part
  have habs1 (w : Ω) : (|P w - m|) = (max (P w - m) 0) + (max (m - P w) 0) := by
    by_cases h : P w ≤ m
    · by_cases h2 : P w < m
      · rw [max_eq_right (sub_nonpos.mpr h2.le), max_eq_left (sub_nonneg.mpr (le_of_lt h2)),
           abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_lt h2))]
        ring
      · have heq : P w = m := le_antisymm h (not_lt.mp h2)
        rw [heq]
        simp
    · have hlt : m < P w := not_le.mp h
      rw [max_eq_left (sub_nonneg.mpr (le_of_lt hlt)), max_eq_right (sub_nonpos.mpr (le_of_lt hlt)),
          abs_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))]
      ring
  -- pointwise: P w - m is the positive part minus the negative part
  have hdiff (w : Ω) : (P w - m) = (max (P w - m) 0) - (max (m - P w) 0) := by
    by_cases h : m < P w
    · rw [max_eq_left (sub_nonneg.mpr (le_of_lt h)), max_eq_right (sub_nonpos.mpr (le_of_lt h))]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)), max_eq_left (sub_nonneg.mpr (not_lt.mp h))]
      ring
  -- ∑ |P w - m| = S + N
  have habs : (∑ w : Ω, (|P w - m|)) = S + N := by
    rw [Finset.sum_congr rfl (fun w _ => habs1 w), Finset.sum_add_distrib]
    rw [← show S = (∑ w : Ω, (max (P w - m) 0)) from by
      change (∑ w : Ω, (if m < P w then P w - m else (0 : ℝ))) = (∑ w : Ω, (max (P w - m) 0))
      rw [Finset.sum_congr rfl (fun w _ => (hmaxp w).symm)]]
  -- ∑ max (P w - m) 0 - N = ∑ (P w - m) = 0, so the two parts are equal
  have hconv : (∑ w : Ω, (P w - m)) = (∑ w : Ω, (max (P w - m) 0)) - N := by
    have h : (∑ w : Ω, (P w - m)) =
        (∑ w : Ω, ((max (P w - m) 0) - (max (m - P w) 0))) := by
      exact Finset.sum_congr rfl (fun w _ => hdiff w)
    rw [h, Finset.sum_sub_distrib]
  have hSN : (∑ w : Ω, (max (P w - m) 0)) - N = 0 := by
    rw [← hconv, hsum0]
  have hNE : N = (∑ w : Ω, (max (P w - m) 0)) := by
    linarith [hSN]
  -- statDist = (∑ |P w - m|) / 2, since uniform Ω w = m
  rw [statDist]
  have hunif : ∀ w : Ω, uniform Ω w = m := fun w => by
    dsimp [uniform]
  rw [show (∑ w : Ω, (|P w - uniform Ω w|)) = (∑ w : Ω, (|P w - m|)) from
    Finset.sum_congr rfl (fun w _ => congrArg (fun q => |P w - q|) (hunif w))]
  -- now: (∑ |P w - m|) / 2 = ∑ if m < P w then P w - m else 0
  rw [habs]
  -- now: (S + N) / 2 = target, with N = S
  -- (S + N) / 2 with N = S
  have hNS : N = S := by
    rw [hNE]
    change (∑ w : Ω, (max (P w - m) 0)) = (∑ w : Ω, (if m < P w then P w - m else (0 : ℝ)))
    rw [Finset.sum_congr rfl (fun w _ => hmaxp w)]
  rw [hNS]
  -- the goal's target is definitionally S (m unfolds to 1 / M)
  change (S + S) / 2 = S
  ring
end P2MHole02_acaab215

/-- Same for the positive part. -/
lemma statDist_pos_part {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : IsDist P) :
    statDist P (uniform Ω) =
      ∑ w : Ω, (if 1 / (Fintype.card Ω : ℝ) < P w then P w - 1 / (Fintype.card Ω : ℝ) else 0) := by
  (first | exact P2MHole02_acaab215.solution P hP | (apply P2MHole02_acaab215.solution <;> assumption))

namespace P2MHole03_65f42245
universe u_1
theorem solution {Ω : Type u_1} [inst : Fintype Ω] (E : Set Ω) :
  probEvent (uniform Ω) E = (∑ w : Ω, if w ∈ E then (1 : ℝ) else (0 : ℝ)) / ↑(Fintype.card Ω) := by
  dsimp only [probEvent, uniform]
  rw [Finset.sum_div]
  apply Finset.sum_congr
  · rfl
  · intro a _
    split_ifs <;> ring
end P2MHole03_65f42245

/-- The uniform law puts mass `1/|Ω|` on each point of `E`. -/
lemma probEvent_uniform_card {Ω : Type*} [Fintype Ω] (E : Set Ω) :
    probEvent (uniform Ω) E = (∑ w : Ω, (if w ∈ E then (1 : ℝ) else 0)) / (Fintype.card Ω : ℝ) := by
  (first | exact P2MHole03_65f42245.solution E | (apply P2MHole03_65f42245.solution <;> assumption))

namespace P2MHole04_590e64ff
universe u_1
/-- Pointwise: `lam / M` (or `0`) is at most `1 / M - P w` (or `0`). -/
lemma p2m_pointwise_step {Ω : Type u_1} [inst : Fintype Ω] (P : Ω → ℝ) (lam M : ℝ)
  (hlam : (0 : ℝ) < lam) (hM : (0 : ℝ) < M) (w : Ω) :
  (if P w < ((1 : ℝ) - lam) / M then lam / M else (0 : ℝ)) ≤
    (if P w < (1 : ℝ) / M then (1 : ℝ) / M - P w else (0 : ℝ)) := by
  by_cases hA : P w < ((1 : ℝ) - lam) / M
  · by_cases hB : P w < (1 : ℝ) / M
    · rw [if_pos hA, if_pos hB, le_sub_iff_add_le]
      have hlt : lam / M + P w < lam / M + ((1 : ℝ) - lam) / M := add_lt_add_right hA (lam / M)
      have hsum : lam / M + ((1 : ℝ) - lam) / M = (1 : ℝ) / M := by
        field_simp [hM.ne']; ring
      rw [hsum] at hlt
      exact le_of_lt hlt
    · have h1 : (1 - lam) / M < (1 : ℝ) / M := by
        have hmul : (1 - lam) * (1 / M) < 1 * (1 / M) :=
          mul_lt_mul_of_pos_right (sub_lt_self 1 hlam) (one_div_pos.mpr hM)
        have hL : (1 - lam) / M = (1 - lam) * (1 / M) := by ring
        have hR : (1 : ℝ) / M = 1 * (1 / M) := by ring
        rw [hR, hL]
        exact hmul
      have hB' : P w < (1 : ℝ) / M := lt_trans hA h1
      exact absurd hB' hB
  · by_cases hB : P w < (1 : ℝ) / M
    · rw [if_neg hA, if_pos hB]
      exact le_of_lt (sub_pos.mpr hB)
    · rw [if_neg hA, if_neg hB]

theorem solution {Ω : Type u_1} [inst : Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (hlam : (0 : ℝ) < lam)
  (hMpos : (0 : ℝ) < ↑(Fintype.card Ω)) :
  (∑ w : Ω, if P w < ((1 : ℝ) - lam) / ↑(Fintype.card Ω) then lam / ↑(Fintype.card Ω) else (0 : ℝ)) ≤
    ∑ w : Ω, if P w < (1 : ℝ) / ↑(Fintype.card Ω) then (1 : ℝ) / ↑(Fintype.card Ω) - P w else (0 : ℝ) := by
  refine Finset.sum_le_sum fun w _ => p2m_pointwise_step P lam (↑(Fintype.card Ω)) hlam hMpos w
end P2MHole04_590e64ff

/-- Lower tail: over `{w | P w < (1-λ)/M}` each point contributes at least `λ/M`
to the negative part, so that part dominates `(λ/M)·(number of such points)`. -/
lemma lower_tail_gap_sum {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hMpos : 0 < (Fintype.card Ω : ℝ)) :
    (∑ w : Ω, (if P w < (1 - lam) / (Fintype.card Ω : ℝ) then lam / (Fintype.card Ω : ℝ) else 0)) ≤
    (∑ w : Ω, (if P w < 1 / (Fintype.card Ω : ℝ) then 1 / (Fintype.card Ω : ℝ) - P w else 0)) := by
  (first | exact P2MHole04_590e64ff.solution P lam hlam hMpos | (apply P2MHole04_590e64ff.solution <;> assumption))

namespace P2MHole05_11eb1dd5
universe u_1
theorem solution {Ω : Type u_1} [inst : Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (hlam : (0 : ℝ) < lam)
  (hMpos : (0 : ℝ) < ↑(Fintype.card Ω)) :
  (∑ w : Ω, if ((1 : ℝ) + lam) / ↑(Fintype.card Ω) < P w then lam / ↑(Fintype.card Ω) else (0 : ℝ)) ≤
    ∑ w : Ω, if (1 : ℝ) / ↑(Fintype.card Ω) < P w then P w - (1 : ℝ) / ↑(Fintype.card Ω) else (0 : ℝ) := by
  have hM : (0 : ℝ) < ↑(Fintype.card Ω) := hMpos
  have hlamM : (0 : ℝ) < lam / ↑(Fintype.card Ω) := div_pos hlam hM
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hL : ((1 : ℝ) + lam) / ↑(Fintype.card Ω) < P w
  · -- LHS term is lam / M; since lam > 0 the RHS condition also holds
    rw [if_pos hL]
    have hsum : ((1 : ℝ) + lam) / ↑(Fintype.card Ω) =
        (1 : ℝ) / ↑(Fintype.card Ω) + lam / ↑(Fintype.card Ω) := by
      field_simp [ne_of_gt hM]
    have hL' : (1 : ℝ) / ↑(Fintype.card Ω) + lam / ↑(Fintype.card Ω) < P w := by
      rwa [← hsum]
    have hPgt : (1 : ℝ) / ↑(Fintype.card Ω) < P w := by
      linarith
    rw [if_pos hPgt]
    rw [← sub_nonneg, sub_sub, sub_nonneg]
    exact le_of_lt hL'
  · -- LHS term is 0
    rw [if_neg hL]
    by_cases hR : (1 : ℝ) / ↑(Fintype.card Ω) < P w
    · rw [if_pos hR, sub_nonneg]
      exact hR.le
    · rw [if_neg hR]
end P2MHole05_11eb1dd5

/-- Upper tail, mirror image with the positive part. -/
lemma upper_tail_gap_sum {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hMpos : 0 < (Fintype.card Ω : ℝ)) :
    (∑ w : Ω, (if (1 + lam) / (Fintype.card Ω : ℝ) < P w then lam / (Fintype.card Ω : ℝ) else 0)) ≤
    (∑ w : Ω, (if 1 / (Fintype.card Ω : ℝ) < P w then P w - 1 / (Fintype.card Ω : ℝ) else 0)) := by
  (first | exact P2MHole05_11eb1dd5.solution P lam hlam hMpos | (apply P2MHole05_11eb1dd5.solution <;> assumption))

/-- Arithmetic: `(λ/M)·c ≤ ε` with `λ, M > 0` implies `c/M ≤ ε/λ`. -/
lemma tail_bound_arith (c lam M ε : ℝ) (hlam : 0 < lam) (hMpos : 0 < M)
    (hb : (lam / M) * c ≤ ε) : c / M ≤ ε / lam := by
  rw [div_le_div_iff₀ hMpos hlam]
  have h1 : c * lam = M * ((lam / M) * c) := by field_simp [hMpos.ne']
  nlinarith [h1, hb]

/-! ## Main statement -/

/-- **Lemma 4.5** (Density bounds from statistical distance), p. 19. Let `P` be a distribution on a
finite set `Ω` of size `M` with `SD(P, U_Ω) ≤ ε`, and `p(w) = Pr[P = w]`. For every `λ > 0`,
`Pr_{w ← U_Ω}[p(w) < (1 − λ)/M] ≤ ε/λ` and `Pr_{w ← U_Ω}[p(w) > (1 + λ)/M] ≤ ε/λ`. -/
theorem solution {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : IsDist P) (ε : ℝ)
    (hε : statDist P (uniform Ω) ≤ ε) (lam : ℝ) (hlam : 0 < lam) :
    probEvent (uniform Ω) {w | P w < (1 - lam) / (Fintype.card Ω : ℝ)} ≤ ε / lam ∧
      probEvent (uniform Ω) {w | (1 + lam) / (Fintype.card Ω : ℝ) < P w} ≤ ε / lam := by
  set M : ℝ := (Fintype.card Ω : ℝ) with hM
  have hMpos : 0 < M := by simpa [hM] using hMpos_of_IsDist P hP
  set Elow : Set Ω := {w | P w < (1 - lam) / M} with hElow
  set Ehigh : Set Ω := {w | (1 + lam) / M < P w} with hEhigh
  have hneg : statDist P (uniform Ω) =
      ∑ w : Ω, (if P w < 1 / M then 1 / M - P w else 0) := by
    simpa [← hM] using statDist_neg_part P hP
  have hpos : statDist P (uniform Ω) =
      ∑ w : Ω, (if 1 / M < P w then P w - 1 / M else 0) := by
    simpa [← hM] using statDist_pos_part P hP
  have hsum_low : (lam / M) * (∑ w : Ω, (if w ∈ Elow then (1 : ℝ) else 0)) ≤ statDist P (uniform Ω) := by
    calc
      _ = ∑ w : Ω, (if w ∈ Elow then lam / M else 0) := by
          rw [Finset.mul_sum]
          congr 1
          funext w
          by_cases hw : w ∈ Elow <;> simp [hw] <;> ring
      _ ≤ ∑ w : Ω, (if P w < 1 / M then 1 / M - P w else 0) := by
          simpa [hElow, hM] using lower_tail_gap_sum P lam hlam hMpos
      _ = statDist P (uniform Ω) := hneg.symm
  have hsum_high : (lam / M) * (∑ w : Ω, (if w ∈ Ehigh then (1 : ℝ) else 0)) ≤ statDist P (uniform Ω) := by
    calc
      _ = ∑ w : Ω, (if w ∈ Ehigh then lam / M else 0) := by
          rw [Finset.mul_sum]
          congr 1
          funext w
          by_cases hw : w ∈ Ehigh <;> simp [hw] <;> ring
      _ ≤ ∑ w : Ω, (if 1 / M < P w then P w - 1 / M else 0) := by
          simpa [hEhigh, hM] using upper_tail_gap_sum P lam hlam hMpos
      _ = statDist P (uniform Ω) := hpos.symm
  refine ⟨?_, ?_⟩
  · calc
      probEvent (uniform Ω) Elow
        = (∑ w : Ω, (if w ∈ Elow then (1 : ℝ) else 0)) / (Fintype.card Ω : ℝ) :=
            probEvent_uniform_card Elow
      _ = (∑ w : Ω, (if w ∈ Elow then (1 : ℝ) else 0)) / M := by rw [← hM]
      _ ≤ ε / lam := tail_bound_arith (∑ w : Ω, (if w ∈ Elow then (1 : ℝ) else 0)) lam M ε
          hlam hMpos (hsum_low.trans hε)
  · calc
      probEvent (uniform Ω) Ehigh
        = (∑ w : Ω, (if w ∈ Ehigh then (1 : ℝ) else 0)) / (Fintype.card Ω : ℝ) :=
            probEvent_uniform_card Ehigh
      _ = (∑ w : Ω, (if w ∈ Ehigh then (1 : ℝ) else 0)) / M := by rw [← hM]
      _ ≤ ε / lam := tail_bound_arith (∑ w : Ω, (if w ∈ Ehigh then (1 : ℝ) else 0)) lam M ε
          hlam hMpos (hsum_high.trans hε)
