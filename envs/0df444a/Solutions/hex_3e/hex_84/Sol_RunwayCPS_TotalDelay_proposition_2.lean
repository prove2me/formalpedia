-- Prove2me | solution 1 for RunwayCPS.TotalDelay.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-09T13:02:34.903643+00:00
-- url     : https://prove2.me/submissions/510453d6-b5de-47b6-bae9-1e5b6cda4998

import Mathlib
import Definitions.hex_c4.hex_b0.Def_RunwayCPS_TotalDelay_Network

open RunwayCPS RunwayCPS.TotalDelay

namespace P2MHole01_e67e10a6
theorem solution {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (p q : Fin n) :
  (totalDelay fun (r : Fin n) => if h : r = p then t q + I.δ (σ q) (σ p) else t r) =
    totalDelay t - (t p - (t q + I.δ (σ q) (σ p))) := by
  have h1 : (fun (r : Fin n) => if h : r = p then t q + I.δ (σ q) (σ p) else t r) =
            (fun (r : Fin n) => t r + (if h : r = p then t q + I.δ (σ q) (σ p) - t p else 0)) := by
    ext r
    by_cases h : r = p
    · simp [h]
    · simp [h]
  unfold totalDelay
  rw [h1, Finset.sum_add_distrib]
  -- Goal: (∑ r : Fin n, (if r = p then t q + I.δ (σ q) (σ p) - t p else 0)) + 
  --       (∑ r : Fin n, t r) = totalDelay t - (t p - (t q + I.δ (σ q) (σ p)))
  have h2 : (∑ r : Fin n, (if h : r = p then t q + I.δ (σ q) (σ p) - t p else 0)) =
            t q + I.δ (σ q) (σ p) - t p := by
    simp only [dite_eq_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_false]
  rw [h2]
  ring
end P2MHole01_e67e10a6

/-- The total delay of a schedule that differs from `t` only at position `p` (with
`t' p = t q + δ(σ q σ p)`) is the original total delay minus the amount removed at `p`. -/
lemma shift_delay {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ)
    (p q : Fin n) :
    totalDelay (fun r => if h : r = p then t q + I.δ (σ q) (σ p) else t r)
      = totalDelay t - (t p - (t q + I.δ (σ q) (σ p))) := by
  (first | exact P2MHole01_e67e10a6.solution I σ t p q | (apply P2MHole01_e67e10a6.solution <;> assumption))

namespace P2MHole02_8c36fcb4
/-
  `t` is feasible, `↑q + 1 = ↑p` (hence `q < p`), and `t q + δ(σq)(σp) ≤ t p`;
  `t' r = if r = p then t q + δ(σq)(σp) else t r` moves position `p` earlier to
  `t q + δ(σq)(σp)` (and leaves every other position unchanged).

  - `p2m_hq_lt_p`: `q < p`.
  - `p2m_nonneq`: `t q + δ(σq)(σp)` is nonnegative.
  - `p2m_sep_after`: separation from `p` to a later position `q' > p` still holds
    because `t' p ≤ t p`.
  - `p2m_sep_before`: separation from an earlier position `p' < p` into `p` still
    holds by the triangle inequality on the positions `p' < q < p` (trivial if
    `p' = q`).
  - `p2m_nonneg_goal`: the nonnegativity conjunct of `IsFeasible` for `t'`.
  - `p2m_sep_goal`: the separation conjunct of `IsFeasible` for `t'`, split on
    whether `p'`/`q'` is the moved position `p`.
  - Pairs not involving `p` keep their `t` values, so the separations there are
    exactly the ones already known from `hfeas`.
-/

theorem p2m_hq_lt_p {n : ℕ} (p q : Fin n) (hqp : ↑q + (1 : ℕ) = ↑p) : q < p := by
  simpa [hqp] using Nat.lt_succ_self (q : ℕ)

theorem p2m_nonneq {n : ℕ} (I : Instance n) (hδ : ∀ (a b : Fin n), (0 : ℝ) ≤ I.δ a b)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (hnon : ∀ (p : Fin n), 0 ≤ t p)
    (p q : Fin n) : 0 ≤ t q + I.δ (σ q) (σ p) :=
  add_nonneg (hnon q) (hδ (σ q) (σ p))

theorem p2m_sep_after {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ)
    (hsep : ∀ (p q : Fin n), p < q → I.δ (σ p) (σ q) ≤ t q - t p)
    (p q q' : Fin n) (hshift : t q + I.δ (σ q) (σ p) ≤ t p)
    (hpq' : p < q') :
    I.δ (σ p) (σ q') ≤ (if h : q' = p then t q + I.δ (σ q) (σ p) else t q') -
        (t q + I.δ (σ q) (σ p)) := by
  have h1 : (if h : q' = p then t q + I.δ (σ q) (σ p) else t q') = t q' := by
    simp [hpq'.ne']
  rw [h1]
  have h2 : t q' - t p ≤ t q' - (t q + I.δ (σ q) (σ p)) :=
    sub_le_sub_left hshift _
  linarith [hsep p q' hpq']

theorem p2m_sep_before {n : ℕ} (I : Instance n)
    (htri : ∀ (a b c : Fin n), I.δ a c ≤ I.δ a b + I.δ b c) (σ : Equiv.Perm (Fin n))
    (t : Fin n → ℝ) (hsep : ∀ (p q : Fin n), p < q → I.δ (σ p) (σ q) ≤ t q - t p)
    (p q : Fin n) (hqp : ↑q + (1 : ℕ) = ↑p) (p' : Fin n) (hlt : p' < p) :
    I.δ (σ p') (σ p) ≤ t q + I.δ (σ q) (σ p) - t p' := by
  by_cases hpq : p' = q
  · subst hpq
    linarith
  · have hltq : p' < q := by
      have h1 : (p' : ℕ) < (q : ℕ) + 1 := by
        simpa [hqp] using (show (p' : ℕ) < (p : ℕ) from hlt)
      have h2 : (p' : ℕ) ≤ (q : ℕ) := Nat.le_of_lt_succ h1
      have h3 : (p' : ℕ) ≠ (q : ℕ) := by
        intro he
        apply hpq
        exact Fin.eq_of_val_eq he
      simpa using Nat.lt_of_le_of_ne h2 h3
    linarith [htri (σ p') (σ q) (σ p), hsep p' q hltq]

theorem p2m_nonneg_goal {n : ℕ} (I : Instance n) (hδ : ∀ (a b : Fin n), (0 : ℝ) ≤ I.δ a b)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (hnon : ∀ (p : Fin n), 0 ≤ t p)
    (p q r : Fin n) :
    0 ≤ (fun (r' : Fin n) => if h : r' = p then t q + I.δ (σ q) (σ p) else t r') r := by
  by_cases hrp : r = p
  · simp [hrp]
    exact p2m_nonneq I hδ σ t hnon p q
  · simp [hrp]
    exact hnon r

theorem p2m_sep_goal {n : ℕ} (I : Instance n)
    (htri : ∀ (a b c : Fin n), I.δ a c ≤ I.δ a b + I.δ b c) (σ : Equiv.Perm (Fin n))
    (t : Fin n → ℝ) (hsep : ∀ (p q : Fin n), p < q → I.δ (σ p) (σ q) ≤ t q - t p)
    (p q p' q' : Fin n) (hqp : ↑q + (1 : ℕ) = ↑p) (hshift : t q + I.δ (σ q) (σ p) ≤ t p)
    (hpq' : p' < q') :
    I.δ (σ p') (σ q') ≤
        (fun (r : Fin n) => if h : r = p then t q + I.δ (σ q) (σ p) else t r) q' -
        (fun (r : Fin n) => if h : r = p then t q + I.δ (σ q) (σ p) else t r) p' := by
  by_cases hp' : p' = p
  · have hpq'' : p < q' := by simpa [hp'] using hpq'
    rw [hp']
    simp
    exact p2m_sep_after I σ t hsep p q q' hshift hpq''
  · by_cases hq' : q' = p
    · have hlt'' : p' < p := by simpa [hq'] using hpq'
      rw [hq']
      simp [hp']
      exact p2m_sep_before I htri σ t hsep p q hqp p' hlt''
    · simp [hq', hp']
      exact hsep p' q' hpq'

theorem solution {n : ℕ} (I : Instance n) (hδ : ∀ (a b : Fin n), (0 : ℝ) ≤ I.δ a b)
  (htri : ∀ (a b c : Fin n), I.δ a c ≤ I.δ a b + I.δ b c) (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ)
  (hfeas : IsFeasible I σ t) (p q : Fin n) (hqp : ↑q + (1 : ℕ) = ↑p) (hshift : t q + I.δ (σ q) (σ p) ≤ t p) :
  IsFeasible I σ fun (r : Fin n) => if h : r = p then t q + I.δ (σ q) (σ p) else t r := by
  rcases hfeas with ⟨hCPS, hPrec, hnon, hsep⟩
  refine ⟨hCPS, hPrec, fun r => p2m_nonneg_goal I hδ σ t hnon p q r,
    fun p' q' hpq' => p2m_sep_goal I htri σ t hsep p q p' q' hqp hshift hpq'⟩
end P2MHole02_8c36fcb4

/-- Shifting position `p` down to `t q + δ(σ q σ p)` (a downward shift, `t q + δ ≤ t p`)
keeps the schedule feasible. The only nontrivial constraint is between a position `a < q`
and `p`; the triangle inequality plus feasibility give `t a + δ(σ a σ p) ≤ t q + δ(σ q σ p)`. -/
-- riskiest
lemma shift_feasible {n : ℕ} (I : Instance n)
    (hδ : ∀ a b : Fin n, 0 ≤ I.δ a b)
    (htri : ∀ a b c : Fin n, I.δ a c ≤ I.δ a b + I.δ b c)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (hfeas : IsFeasible I σ t)
    (p q : Fin n) (hqp : (q : ℕ) + 1 = (p : ℕ)) (hshift : t q + I.δ (σ q) (σ p) ≤ t p) :
    IsFeasible I σ (fun r => if h : r = p then t q + I.δ (σ q) (σ p) else t r) := by
  (first | exact P2MHole02_8c36fcb4.solution I hδ htri σ t hfeas p q hqp hshift | (apply P2MHole02_8c36fcb4.solution <;> assumption))

theorem solution {n : ℕ} (I : Instance n)
    (hδ : ∀ a b : Fin n, 0 ≤ I.δ a b)
    (htri : ∀ a b c : Fin n, I.δ a c ≤ I.δ a b + I.δ b c)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (hfeas : IsFeasible I σ t)
    (hopt : ∀ (σ' : Equiv.Perm (Fin n)) (t' : Fin n → ℝ), IsFeasible I σ' t' →
      totalDelay t ≤ totalDelay t') :
    ∀ (p q : Fin n), (q : ℕ) + 1 = (p : ℕ) → t p - t q = I.δ (σ q) (σ p) := by
  intro p q hqp
  have hlt : q < p := by omega
  have hge : I.δ (σ q) (σ p) ≤ t p - t q := hfeas.2.2.2 q p hlt
  have hle : t p ≤ t q + I.δ (σ q) (σ p) := by
    by_contra hslack
    have hlt' : t q + I.δ (σ q) (σ p) < t p := not_le.mp hslack
    let t' : Fin n → ℝ := fun r => if h : r = p then t q + I.δ (σ q) (σ p) else t r
    have hfeas' : IsFeasible I σ t' := shift_feasible I hδ htri σ t hfeas p q hqp hlt'.le
    have hdel : totalDelay t' < totalDelay t := by
      have hpos : 0 < t p - (t q + I.δ (σ q) (σ p)) := sub_pos.mpr hlt'
      have hA := shift_delay I σ t p q
      linarith
    have hopt' : totalDelay t ≤ totalDelay t' := hopt σ t' hfeas'
    linarith
  have hle2 : t p - t q ≤ I.δ (σ q) (σ p) := by linarith
  exact le_antisymm hle2 hge
