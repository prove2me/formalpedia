-- Prove2me | solution 2 for HuKim2026AlternatingSum.branches
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:58:39.473168+00:00
-- url     : https://prove2.me/submissions/90477448-ce92-4de1-a119-6c2589a1428d

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

open HuKim2026AlternatingSum Polynomial Finset Filter Topology

lemma delta_C (c : ℚ) : delta (C c) = 0 := by simp [delta, shift]

lemma natDegree_delta_le (p : ℚ[X]) (n : ℕ) (h : p.natDegree ≤ n + 1) : (delta p).natDegree ≤ n := by
  by_cases hp : p.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hp
    obtain ⟨c, rfl⟩ := hp
    simp [delta_C]
  · unfold delta shift
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have hX1 : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
    have hX1' : (X + 1 : ℚ[X]).leadingCoeff = 1 := by
      have := monic_X_add_C (1:ℚ); simpa using this.leadingCoeff
    have hnd : (p.comp (X + 1)).natDegree = p.natDegree := by
      rw [natDegree_comp, hX1]; simp
    have hlc : (p.comp (X + 1)).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [hX1]; simp), hX1']; simp
    have hc0 : p.comp (X + 1) ≠ 0 := by
      intro h0; rw [h0] at hnd; simp at hnd; exact hp hnd.symm
    have hdeg : (p.comp (X + 1)).degree = p.degree := by
      rw [degree_eq_natDegree hp0, degree_eq_natDegree hc0, hnd]
    have := degree_sub_lt hdeg hc0 hlc
    by_cases hz : p.comp (X + 1) - p = 0
    · simp [hz]
    · rw [degree_eq_natDegree hz, hdeg, degree_eq_natDegree hp0] at this
      have : (p.comp (X + 1) - p).natDegree < p.natDegree := by exact_mod_cast this
      omega

lemma iter_delta_zero (n : ℕ) : ∀ p : ℚ[X], p.natDegree ≤ n → delta^[n+1] p = 0 := by
  induction n with
  | zero =>
    intro p hp
    rw [eq_C_of_natDegree_le_zero hp]
    simp [delta_C]
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ]
    exact ih _ (natDegree_delta_le p n hp)

lemma shift_eq (g : ℚ[X]) : shift g = g + delta g := by simp [delta]

lemma avgInv_companion (f : ℚ[X]) : avgInv f + shift (avgInv f) = C 2 * f := by
  set n := f.natDegree
  have hz := iter_delta_zero n f le_rfl
  have hshift : ∀ p q : ℚ[X], shift (p + q) = shift p + shift q := by intro p q; simp [shift]
  have hdl : ∀ (c : ℚ) (p : ℚ[X]), delta (C c * p) = C c * delta p := by
    intro c p; simp [delta, shift, mul_sub]
  have hsum : ∀ s : Finset ℕ, ∀ F : ℕ → ℚ[X], delta (∑ k ∈ s, F k) = ∑ k ∈ s, delta (F k) := by
    intro s F; induction s using Finset.induction_on with
    | empty => simp [delta, shift]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; simp [delta, shift]; ring
  have hit : ∀ k, delta (delta^[k] f) = delta^[k+1] f := by
    intro k; rw [Function.iterate_succ_apply']
  rw [shift_eq]
  have : avgInv f + (avgInv f + delta (avgInv f)) = C 2 * f := by
    unfold avgInv
    rw [hsum]
    simp only [hdl, hit]
    have hA := Finset.sum_range_succ' (fun k => C ((-1/2:ℚ)^k) * delta^[k] f) n
    have hB := Finset.sum_range_succ (fun k => C ((-1/2:ℚ)^k) * delta^[k+1] f) n
    simp only [Function.iterate_zero, id, pow_zero, map_one, one_mul] at hA
    rw [hz, mul_zero, add_zero] at hB
    have hn : f.natDegree = n := rfl
    rw [hn, hA, hB]
    have key : ∑ k ∈ range n, (C (2:ℚ) * (C ((-1/2:ℚ)^(k+1)) * delta^[k+1] f) + C ((-1/2:ℚ)^k) * delta^[k+1] f) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have : C (2:ℚ) * C ((-1/2:ℚ)^(k+1)) + C ((-1/2:ℚ)^k) = 0 := by
        rw [← C_mul, ← C_add]
        have : (2:ℚ) * ((-1/2:ℚ)^(k+1)) + (-1/2:ℚ)^k = 0 := by ring
        rw [this]; simp
      calc _ = (C (2:ℚ) * C ((-1/2:ℚ)^(k+1)) + C ((-1/2:ℚ)^k)) * delta^[k+1] f := by ring
        _ = 0 := by rw [this, zero_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at key
    have e2 : C (2:ℚ) = (2:ℚ[X]) := map_ofNat C 2
    rw [e2] at key ⊢
    linear_combination key
  exact this

lemma companion_eval (f : ℚ[X]) (x : ℚ) :
    (avgInv f).eval x + (avgInv f).eval (x + 1) = 2 * f.eval x := by
  have h := congrArg (Polynomial.eval x) (avgInv_companion f)
  simpa [shift] using h

lemma collapse_aux (f : ℚ[X]) (m : ℕ) :
    2 * S (m + 1) f = Lam f + (-1) ^ m * (avgInv f).eval ((m + 1 : ℕ) : ℚ) := by
  induction m with
  | zero =>
    have := companion_eval f 0
    simp [S, Lam] at *
    linarith
  | succ m ih =>
    have h := companion_eval f ((m + 1 : ℕ) : ℚ)
    have hS : S (m + 1 + 1) f = S (m + 1) f + (-1) ^ (m + 1) * f.eval ((m + 1 : ℕ) : ℚ) := by
      simp [S, Finset.sum_range_succ]
    rw [hS]
    push_cast at *
    rw [mul_add, ih]
    have : (-1:ℚ) ^ (m + 1) = -(-1) ^ m := by ring
    rw [this]
    linear_combination (-1) ^ m * h

theorem solution (f : ℚ[X]) (m : ℕ) :
    (Even m → 2 * S m f = Lam f - (avgInv f).eval (m : ℚ)) ∧
      (Odd m → 2 * S m f = Lam f + (avgInv f).eval (m : ℚ)) := by
  rcases m with _ | k
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    simp [S, Lam]
  · have h := collapse_aux f k
    constructor
    · intro he
      have ho : Odd k := by
        rcases he with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      rw [h, ho.neg_one_pow]; push_cast; ring
    · intro ho
      have he : Even k := by
        rcases ho with ⟨r, hr⟩; exact ⟨r, by omega⟩
      rw [h, he.neg_one_pow]; push_cast; ring
