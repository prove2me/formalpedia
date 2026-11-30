-- Prove2me | solution 1 for Makespan3.online_lower
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T15:12:59.033024+00:00
-- url     : https://prove2.me/submissions/fda446f6-e8db-4248-8f8a-f072a2ea806f

import Definitions.hex_99.hex_97.Def_Makespan3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Basic

open Makespan3

namespace Makespan3.OnlineLowerProof

/-- Matching of the jobs released by `t` in an instance and in a prefix extension of it
whose new jobs all arrive after `t`. -/
def extEquiv {n n' : ℕ} (I : Instance n) (I' : Instance n') (h : n ≤ n') (r t : ℝ)
    (ht : t < r) (hrel : ∀ j : Fin n, I'.release (Fin.castLE h j) = I.release j)
    (hnew : ∀ j : Fin n', n ≤ j.val → r < I'.release j) :
    {j // I.release j ≤ t} ≃ {j // I'.release j ≤ t} where
  toFun j := ⟨Fin.castLE h j.1, by rw [hrel]; exact j.2⟩
  invFun j := ⟨⟨j.1.val, by
      by_contra hc
      push Not at hc
      have := hnew j.1 hc
      linarith [j.2]⟩, by
      have h1 := hrel ⟨j.1.val, by
        by_contra hc
        push Not at hc
        have := hnew j.1 hc
        linarith [j.2]⟩
      have h2 : Fin.castLE h ⟨j.1.val, by
        by_contra hc
        push Not at hc
        have := hnew j.1 hc
        linarith [j.2]⟩ = j.1 := Fin.ext rfl
      rw [← h1, h2]
      exact j.2⟩
  left_inv j := by rfl
  right_inv j := by rfl

/-- Starts made before the first new arrival agree between an instance and a prefix
extension; in particular a start before `r` in either run is a start in both. -/
theorem keep (S : OnlineScheduler) {n n' : ℕ} (I : Instance n) (I' : Instance n')
    (h : n ≤ n') (r : ℝ) (hv : Valid I) (hv' : Valid I')
    (hrel : ∀ j : Fin n, I'.release (Fin.castLE h j) = I.release j)
    (hsz : ∀ j : Fin n, I'.size (Fin.castLE h j) = I.size j)
    (hnew : ∀ j : Fin n', n ≤ j.val → r < I'.release j) (j : Fin n)
    (hj : (S.run I).start j < r ∨ (S.run I').start (Fin.castLE h j) < r) :
    (S.run I').start (Fin.castLE h j) = (S.run I).start j ∧
      (S.run I').machine (Fin.castLE h j) = (S.run I).machine j := by
  rcases hj with hj | hj
  · set t := (S.run I).start j with ht
    have hrj : I.release j ≤ t := (S.feasible I hv).1 j
    let e := extEquiv I I' h r t hj hrel hnew
    have hsp : SamePast I I' t e := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have : a.1 < b.1 := hab
        show Fin.castLE h a.1 < Fin.castLE h b.1
        exact this
      · intro a
        exact ⟨hrel a.1, hsz a.1⟩
    exact S.online I I' t e hv hv' hsp ⟨j, hrj⟩ le_rfl
  · set t := (S.run I').start (Fin.castLE h j) with ht
    have hrj : I'.release (Fin.castLE h j) ≤ t := (S.feasible I' hv').1 _
    let e := extEquiv I I' h r t hj hrel hnew
    have hsp : SamePast I' I t e.symm := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have : a.1 < b.1 := hab
        show (e.symm a).1 < (e.symm b).1
        exact this
      · intro a
        have hlt : a.1.val < n := by
          by_contra hc
          push Not at hc
          have := hnew a.1 hc
          linarith [a.2]
        have h2 : Fin.castLE h ⟨a.1.val, hlt⟩ = a.1 := Fin.ext rfl
        show I.release ⟨a.1.val, hlt⟩ = I'.release a.1 ∧ I.size ⟨a.1.val, hlt⟩ = I'.size a.1
        rw [← hrel, ← hsz, h2]
        exact ⟨rfl, rfl⟩
    have := S.online I' I t e.symm hv' hv hsp ⟨Fin.castLE h j, hrj⟩ le_rfl
    have hj' : (e.symm ⟨Fin.castLE h j, hrj⟩).1 = j := Fin.ext rfl
    rw [hj'] at this
    exact ⟨this.1.symm, this.2.symm⟩

theorem fin3_avoid : ∀ m a b c : Fin 3, a ≠ m → b ≠ m → c ≠ m → a = b ∨ a = c ∨ b = c := by
  decide

/-- Three jobs that start after job `0` begins: one of them waits for job `0` or two of
them share a machine. -/
theorem three_after {I : Instance 4} {σ : Schedule 4} (hf : Feasible I σ)
    (hpos : ∀ k, 0 < I.size k) (h1 : σ.start 0 < σ.start 1) (h2 : σ.start 0 < σ.start 2)
    (h3 : σ.start 0 < σ.start 3) :
    σ.start 0 + I.size 0 ≤ σ.start 1 ∨ σ.start 0 + I.size 0 ≤ σ.start 2 ∨
      σ.start 0 + I.size 0 ≤ σ.start 3 ∨ σ.machine 1 = σ.machine 2 ∨
      σ.machine 1 = σ.machine 3 ∨ σ.machine 2 = σ.machine 3 := by
  have key : ∀ k : Fin 4, k ≠ 0 → σ.start 0 < σ.start k → σ.machine k = σ.machine 0 →
      σ.start 0 + I.size 0 ≤ σ.start k := by
    intro k hk hlt hm
    rcases hf.2 0 k (Ne.symm hk) hm.symm with h | h
    · exact h
    · have := hpos k; linarith
  by_cases m1 : σ.machine 1 = σ.machine 0
  · exact Or.inl (key 1 (by decide) h1 m1)
  by_cases m2 : σ.machine 2 = σ.machine 0
  · exact Or.inr (Or.inl (key 2 (by decide) h2 m2))
  by_cases m3 : σ.machine 3 = σ.machine 0
  · exact Or.inr (Or.inr (Or.inl (key 3 (by decide) h3 m3)))
  right; right; right
  exact fin3_avoid _ _ _ _ m1 m2 m3


/-! ### Online case analyses on four-job schedules -/

section Online
variable {I : Instance 4} {σ : Schedule 4}

/-- Two jobs released just after `u`, when job `0` runs from `s` and job `1` from `u`. -/
theorem burst_online (hf : Feasible I σ) (hpos : ∀ k, 0 < I.size k) {s u z w X : ℝ}
    (h0 : σ.start 0 = s) (hz0 : I.size 0 = 1) (h1 : σ.start 1 = u) (hz1 : I.size 1 = z)
    (hz2 : I.size 2 = w) (hz3 : I.size 3 = w) (hsu : s < u) (hu1 : u < s + 1)
    (h2 : u < σ.start 2) (h3 : u < σ.start 3)
    (hX1 : X ≤ s + 1 + w) (hX2 : X ≤ u + z + w) (hX3 : X ≤ u + 2 * w) :
    ∃ k, X ≤ σ.start k + I.size k := by
  have p2 := hpos 2; have p3 := hpos 3
  rw [hz2] at p2; rw [hz3] at p3
  rcases three_after hf hpos (by linarith) (by linarith) (by linarith) with
    h | h | h | h | h | h
  · rw [h0, hz0, h1] at h; linarith
  · exact ⟨2, by rw [h0, hz0] at h; rw [hz2]; linarith⟩
  · exact ⟨3, by rw [h0, hz0] at h; rw [hz3]; linarith⟩
  · rcases hf.2 1 2 (by decide) h with h' | h'
    · exact ⟨2, by rw [h1, hz1] at h'; rw [hz2]; linarith⟩
    · rw [hz2, h1] at h'; linarith
  · rcases hf.2 1 3 (by decide) h with h' | h'
    · exact ⟨3, by rw [h1, hz1] at h'; rw [hz3]; linarith⟩
    · rw [hz3, h1] at h'; linarith
  · rcases hf.2 2 3 (by decide) h with h' | h'
    · exact ⟨3, by rw [hz2] at h'; rw [hz3]; linarith⟩
    · exact ⟨2, by rw [hz3] at h'; rw [hz2]; linarith⟩

/-- Three jobs that all start after times `b k > s`, while job `0` runs from `s`. -/
theorem late_online (hf : Feasible I σ) (hpos : ∀ k, 0 < I.size k) {s b1 b2 b3 X : ℝ}
    (h0 : σ.start 0 = s) (hz0 : I.size 0 = 1)
    (h1 : b1 ≤ σ.start 1) (h2 : b2 ≤ σ.start 2) (h3 : b3 ≤ σ.start 3)
    (hb1 : s < b1) (hb2 : s < b2) (hb3 : s < b3)
    (hX1 : X ≤ s + 1 + I.size 1) (hX2 : X ≤ s + 1 + I.size 2) (hX3 : X ≤ s + 1 + I.size 3)
    (h12 : X ≤ b1 + I.size 1 + I.size 2) (h21 : X ≤ b2 + I.size 1 + I.size 2)
    (h13 : X ≤ b1 + I.size 1 + I.size 3) (h31 : X ≤ b3 + I.size 1 + I.size 3)
    (h23 : X ≤ b2 + I.size 2 + I.size 3) (h32 : X ≤ b3 + I.size 2 + I.size 3) :
    ∃ k, X ≤ σ.start k + I.size k := by
  rcases three_after hf hpos (by linarith) (by linarith) (by linarith) with
    h | h | h | h | h | h
  · exact ⟨1, by rw [h0, hz0] at h; linarith⟩
  · exact ⟨2, by rw [h0, hz0] at h; linarith⟩
  · exact ⟨3, by rw [h0, hz0] at h; linarith⟩
  · rcases hf.2 1 2 (by decide) h with h' | h'
    · exact ⟨2, by linarith⟩
    · exact ⟨1, by linarith⟩
  · rcases hf.2 1 3 (by decide) h with h' | h'
    · exact ⟨3, by linarith⟩
    · exact ⟨1, by linarith⟩
  · rcases hf.2 2 3 (by decide) h with h' | h'
    · exact ⟨3, by linarith⟩
    · exact ⟨2, by linarith⟩

/-- Case C2 (i): job `1` started in `[F - p, x)`, job `2` at `x < F - q`. -/
theorem c2a_online (hf : Feasible I σ) (hpos : ∀ k, 0 < I.size k) {s p q L x X : ℝ}
    (h0 : σ.start 0 = s) (hz0 : I.size 0 = 1) (hz1 : I.size 1 = p) (hz2 : I.size 2 = q)
    (hz3 : I.size 3 = L) (h2 : σ.start 2 = x) (h1a : s + 1 - p ≤ σ.start 1)
    (h1b : σ.start 1 < x) (hx : x < s + 1 - q) (h3 : x < σ.start 3) (hsp : s < s + 1 - p)
    (hX2 : X ≤ x + q + L) :
    ∃ k, X ≤ σ.start k + I.size k := by
  have pL := hpos 3; rw [hz3] at pL
  have pq := hpos 2; rw [hz2] at pq
  rcases three_after hf hpos (by linarith) (by linarith) (by linarith) with
    h | h | h | h | h | h
  · rw [h0, hz0] at h; linarith
  · rw [h0, hz0] at h; linarith
  · exact ⟨3, by rw [h0, hz0] at h; rw [hz3]; linarith⟩
  · rcases hf.2 1 2 (by decide) h with h' | h'
    · rw [hz1] at h'; linarith
    · rw [hz2] at h'; linarith
  · rcases hf.2 1 3 (by decide) h with h' | h'
    · exact ⟨3, by rw [hz1] at h'; rw [hz3]; linarith⟩
    · rw [hz3] at h'; linarith
  · rcases hf.2 2 3 (by decide) h with h' | h'
    · exact ⟨3, by rw [hz2, h2] at h'; rw [hz3]; linarith⟩
    · rw [hz3, h2] at h'; linarith

/-- Case C2 (ii): job `1` has not started before `x`, and `x ≥ v + ε`. -/
theorem c2b_online (hf : Feasible I σ) (hpos : ∀ k, 0 < I.size k) {s p q L x X : ℝ}
    (h0 : σ.start 0 = s) (hz0 : I.size 0 = 1) (hz1 : I.size 1 = p) (hz2 : I.size 2 = q)
    (hz3 : I.size 3 = L) (h2 : σ.start 2 = x) (h1 : x ≤ σ.start 1)
    (hx : x < s + 1 - q) (hsx : s < x) (h3 : x < σ.start 3)
    (hX0 : X ≤ s + 1 + p) (hX1 : X ≤ s + 1 + L) (hX2 : X ≤ x + q + L)
    (hX3 : X ≤ x + q + p) (hX4 : X ≤ x + p + L) :
    ∃ k, X ≤ σ.start k + I.size k := by
  have pL := hpos 3; rw [hz3] at pL
  have pp := hpos 1; rw [hz1] at pp
  have pq := hpos 2; rw [hz2] at pq
  rcases three_after hf hpos (by linarith) (by linarith) (by linarith) with
    h | h | h | h | h | h
  · exact ⟨1, by rw [h0, hz0] at h; rw [hz1]; linarith⟩
  · rw [h0, hz0, h2] at h; linarith
  · exact ⟨3, by rw [h0, hz0] at h; rw [hz3]; linarith⟩
  · rcases hf.2 1 2 (by decide) h with h' | h'
    · rw [hz1] at h'; linarith
    · exact ⟨1, by rw [hz2, h2] at h'; rw [hz1]; linarith⟩
  · rcases hf.2 1 3 (by decide) h with h' | h'
    · exact ⟨3, by rw [hz1] at h'; rw [hz3]; linarith⟩
    · exact ⟨1, by rw [hz3] at h'; rw [hz1]; linarith⟩
  · rcases hf.2 2 3 (by decide) h with h' | h'
    · exact ⟨3, by rw [hz2, h2] at h'; rw [hz3]; linarith⟩
    · rw [hz3, h2] at h'; linarith

end Online

end Makespan3.OnlineLowerProof

namespace Makespan3.OnlineLowerProof

/-! ### Offline schedules -/

theorem off1 : OfflineBy (⟨![0], ![1]⟩ : Instance 1) 1 := by
  refine ⟨⟨![0], ![0]⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i; simp
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro i; fin_cases i; simp

theorem offB1 {s ε : ℝ} (h0 : 0 ≤ s + ε) (hε : 0 ≤ ε) :
    OfflineBy (⟨![0, s + ε], ![1, 1 - s]⟩ : Instance 2) (1 + ε) := by
  refine ⟨⟨![0, s + ε], ![0, 1]⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i j hij hm; fin_cases i <;> fin_cases j <;> simp at hij hm
  · intro i; fin_cases i <;> simp <;> linarith

theorem offBurst {s ε u z w T : ℝ} (h0 : 0 ≤ s + ε) (h1 : s + ε ≤ 1) (h2 : 0 ≤ u + ε)
    (hT0 : 1 ≤ T) (hT1 : 1 + z ≤ T) (hT2 : u + ε + w ≤ T) :
    OfflineBy (⟨![0, s + ε, u + ε, u + ε], ![1, z, w, w]⟩ : Instance 4) T := by
  refine ⟨⟨![0, 1, u + ε, u + ε], ![0, 0, 1, 2]⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i j hij hm; fin_cases i <;> fin_cases j <;> simp at hij hm ⊢
  · intro i; fin_cases i <;> simp <;> linarith

theorem offA2 {s ε p : ℝ} (h0 : 0 ≤ s + ε) (hp : s + 1 - p ≤ s + ε + p) (hp1 : p ≤ 1)
    (hs : 0 ≤ s + 1 - p) (hε : 0 ≤ ε) :
    OfflineBy (⟨![0, s + ε, s + 1 - p, s + 1 - p], ![1, p, p, 1 - p]⟩ : Instance 4)
      (s + 1 + ε) := by
  refine ⟨⟨![0, s + ε, s + 1 - p, s + ε + p], ![0, 1, 2, 1]⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i j hij hm; fin_cases i <;> fin_cases j <;> simp at hij hm ⊢
  · intro i; fin_cases i <;> simp <;> linarith

theorem offC2 {s ε p q τ x L T : ℝ} (h0 : 0 ≤ s + ε) (hτ : τ ≤ s + p) (hq : 0 ≤ q) (hT0 : 1 ≤ T)
    (hT1 : s + p + q + ε ≤ T) (hT2 : x + ε + L ≤ T) :
    OfflineBy (⟨![0, s + ε, τ + ε, x + ε], ![1, p, q, L]⟩ : Instance 4) T := by
  refine ⟨⟨![0, s + ε, s + p + ε, x + ε], ![0, 1, 1, 2]⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i j hij hm; fin_cases i <;> fin_cases j <;> simp at hij hm ⊢ <;>
      first | (left; linarith) | (right; linarith)
  · intro i; fin_cases i <;> simp <;> linarith

theorem offC3 {s ε p q τ T0 c T : ℝ} (h0 : 0 ≤ s + ε) (hT0' : T0 ≤ s + p + ε)
    (hT0 : 1 ≤ T) (hT1 : s + p + ε ≤ T) (hT2 : τ + ε + q ≤ T) (hT3 : s + p + ε + c ≤ T) :
    OfflineBy (⟨![0, s + ε, τ + ε, T0], ![1, p, q, c]⟩ : Instance 4) T := by
  refine ⟨⟨![0, s + ε, τ + ε, s + p + ε], ![0, 1, 2, 1]⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i j hij hm; fin_cases i <;> fin_cases j <;> simp at hij hm ⊢ <;>
      first | (left; linarith) | (right; linarith)
  · intro i; fin_cases i <;> simp <;> linarith

end Makespan3.OnlineLowerProof

namespace Makespan3.OnlineLowerProof

/-! ### Glue -/

theorem keep_idx (S : OnlineScheduler) {n n' : ℕ} (I : Instance n) (I' : Instance n')
    (h : n ≤ n') (R : ℝ) (hv : Valid I) (hv' : Valid I')
    (hrel : ∀ j : Fin n, I'.release (Fin.castLE h j) = I.release j)
    (hsz : ∀ j : Fin n, I'.size (Fin.castLE h j) = I.size j)
    (hnew : ∀ j : Fin n', n ≤ j.val → R ≤ I'.release j) (j : Fin n) (j' : Fin n')
    (hjj : j'.val = j.val) (hj : (S.run I).start j < R ∨ (S.run I').start j' < R) :
    (S.run I').start j' = (S.run I).start j ∧ (S.run I').machine j' = (S.run I).machine j := by
  have : Fin.castLE h j = j' := Fin.ext hjj.symm
  subst this
  rcases hj with hj | hj
  · refine keep S I I' h (((S.run I).start j + R) / 2) hv hv' hrel hsz
      (fun k hk => by have := hnew k hk; linarith) j (Or.inl (by linarith))
  · refine keep S I I' h (((S.run I').start (Fin.castLE h j) + R) / 2) hv hv' hrel hsz
      (fun k hk => by have := hnew k hk; linarith) j (Or.inr (by linarith))

theorem contra {S : OnlineScheduler} {ρ : ℝ} (hc : Competitive S ρ) {n : ℕ} {I : Instance n}
    (hv : Valid I) {T X : ℝ} (hoff : OfflineBy I T) (hlt : ρ * T < X)
    (hk : ∃ k, X ≤ (S.run I).start k + I.size k) : False := by
  obtain ⟨k, hk⟩ := hk
  have := hc n I hv T hoff k
  linarith

theorem valid2 {r0 r1 z0 z1 : ℝ} (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (g0 : 0 < z0) (g1 : 0 < z1) :
    Valid (⟨![r0, r1], ![z0, z1]⟩ : Instance 2) := by
  refine ⟨by norm_num, fun j => ?_⟩
  fin_cases j
  · exact ⟨h0, g0⟩
  · exact ⟨h1, g1⟩

theorem valid3 {r0 r1 r2 z0 z1 z2 : ℝ} (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2)
    (g0 : 0 < z0) (g1 : 0 < z1) (g2 : 0 < z2) :
    Valid (⟨![r0, r1, r2], ![z0, z1, z2]⟩ : Instance 3) := by
  refine ⟨by norm_num, fun j => ?_⟩
  fin_cases j
  · exact ⟨h0, g0⟩
  · exact ⟨h1, g1⟩
  · exact ⟨h2, g2⟩

theorem valid4 {r0 r1 r2 r3 z0 z1 z2 z3 : ℝ} (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2)
    (h3 : 0 ≤ r3) (g0 : 0 < z0) (g1 : 0 < z1) (g2 : 0 < z2) (g3 : 0 < z3) :
    Valid (⟨![r0, r1, r2, r3], ![z0, z1, z2, z3]⟩ : Instance 4) := by
  refine ⟨by norm_num, fun j => ?_⟩
  fin_cases j
  · exact ⟨h0, g0⟩
  · exact ⟨h1, g1⟩
  · exact ⟨h2, g2⟩
  · exact ⟨h3, g3⟩

/-! ### Extension facts for the concrete instances -/

theorem ext12 {r0 r1 z0 z1 r : ℝ} (hr : r ≤ r1) :
    (∀ j : Fin 1, (⟨![r0, r1], ![z0, z1]⟩ : Instance 2).release (Fin.castLE (by norm_num) j) =
      (⟨![r0], ![z0]⟩ : Instance 1).release j) ∧
    (∀ j : Fin 1, (⟨![r0, r1], ![z0, z1]⟩ : Instance 2).size (Fin.castLE (by norm_num) j) =
      (⟨![r0], ![z0]⟩ : Instance 1).size j) ∧
    (∀ j : Fin 2, 1 ≤ j.val → r ≤ (⟨![r0, r1], ![z0, z1]⟩ : Instance 2).release j) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j hj => ?_⟩
  · fin_cases j; rfl
  · fin_cases j; rfl
  · fin_cases j
    · simp at hj
    · exact hr

theorem ext23 {r0 r1 r2 z0 z1 z2 r : ℝ} (hr : r ≤ r2) :
    (∀ j : Fin 2, (⟨![r0, r1, r2], ![z0, z1, z2]⟩ : Instance 3).release
      (Fin.castLE (by norm_num) j) = (⟨![r0, r1], ![z0, z1]⟩ : Instance 2).release j) ∧
    (∀ j : Fin 2, (⟨![r0, r1, r2], ![z0, z1, z2]⟩ : Instance 3).size
      (Fin.castLE (by norm_num) j) = (⟨![r0, r1], ![z0, z1]⟩ : Instance 2).size j) ∧
    (∀ j : Fin 3, 2 ≤ j.val → r ≤ (⟨![r0, r1, r2], ![z0, z1, z2]⟩ : Instance 3).release j) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j hj => ?_⟩
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · fin_cases j
    · simp at hj
    · simp at hj
    · exact hr

theorem ext24 {r0 r1 r2 r3 z0 z1 z2 z3 r : ℝ} (hr2 : r ≤ r2) (hr3 : r ≤ r3) :
    (∀ j : Fin 2, (⟨![r0, r1, r2, r3], ![z0, z1, z2, z3]⟩ : Instance 4).release
      (Fin.castLE (by norm_num) j) = (⟨![r0, r1], ![z0, z1]⟩ : Instance 2).release j) ∧
    (∀ j : Fin 2, (⟨![r0, r1, r2, r3], ![z0, z1, z2, z3]⟩ : Instance 4).size
      (Fin.castLE (by norm_num) j) = (⟨![r0, r1], ![z0, z1]⟩ : Instance 2).size j) ∧
    (∀ j : Fin 4, 2 ≤ j.val →
      r ≤ (⟨![r0, r1, r2, r3], ![z0, z1, z2, z3]⟩ : Instance 4).release j) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j hj => ?_⟩
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · fin_cases j
    · simp at hj
    · simp at hj
    · exact hr2
    · exact hr3

theorem ext34 {r0 r1 r2 r3 z0 z1 z2 z3 r : ℝ} (hr : r ≤ r3) :
    (∀ j : Fin 3, (⟨![r0, r1, r2, r3], ![z0, z1, z2, z3]⟩ : Instance 4).release
      (Fin.castLE (by norm_num) j) = (⟨![r0, r1, r2], ![z0, z1, z2]⟩ : Instance 3).release j) ∧
    (∀ j : Fin 3, (⟨![r0, r1, r2, r3], ![z0, z1, z2, z3]⟩ : Instance 4).size
      (Fin.castLE (by norm_num) j) = (⟨![r0, r1, r2], ![z0, z1, z2]⟩ : Instance 3).size j) ∧
    (∀ j : Fin 4, 3 ≤ j.val →
      r ≤ (⟨![r0, r1, r2, r3], ![z0, z1, z2, z3]⟩ : Instance 4).release j) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j hj => ?_⟩
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · fin_cases j
    · simp at hj
    · simp at hj
    · simp at hj
    · exact hr

end Makespan3.OnlineLowerProof

namespace Makespan3.OnlineLowerProof

/-! ### Branches of the adversary -/

/-- The two-job state after `J0` (size `1`, start `s`) and `J1` (size `z`, release `s+ε`). -/
abbrev I2 (s ε z : ℝ) : Instance 2 := ⟨![0, s + ε], ![1, z]⟩

theorem burst_branch {S : OnlineScheduler} {ρ : ℝ} (hc : Competitive S ρ)
    {s ε z u w X T : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hs1 : s + ε ≤ 1) (hz : 0 < z) (hw : 0 < w)
    (h0 : (S.run (I2 s ε z)).start 0 = s) (h1 : (S.run (I2 s ε z)).start 1 = u)
    (hu : u < s + 1)
    (hX1 : X ≤ s + 1 + w) (hX2 : X ≤ u + z + w) (hX3 : X ≤ u + 2 * w)
    (hT0 : 1 ≤ T) (hT1 : 1 + z ≤ T) (hT2 : u + ε + w ≤ T) (hlt : ρ * T < X) : False := by
  have hv2 : Valid (I2 s ε z) := valid2 le_rfl (by linarith) one_pos hz
  have hu0 : s + ε ≤ u := by
    have := (S.feasible _ hv2).1 1; rw [h1] at this; exact this
  let J : Instance 4 := ⟨![0, s + ε, u + ε, u + ε], ![1, z, w, w]⟩
  have hv : Valid J := valid4 le_rfl (by linarith) (by linarith) (by linarith) one_pos hz hw hw
  obtain ⟨er, es, en⟩ := ext24 (r0 := 0) (r1 := s + ε) (z0 := 1) (z1 := z) (z2 := w) (z3 := w)
    le_rfl le_rfl
  have k0 := keep_idx S (I2 s ε z) J (by norm_num) (u + ε) hv2 hv er es en 0 0 rfl
    (Or.inl (by rw [h0]; linarith))
  have k1 := keep_idx S (I2 s ε z) J (by norm_num) (u + ε) hv2 hv er es en 1 1 rfl
    (Or.inl (by rw [h1]; linarith))
  rw [h0] at k0; rw [h1] at k1
  have hf := S.feasible J hv
  have r2 := hf.1 2; have r3 := hf.1 3
  have hpos : ∀ k, 0 < J.size k := fun k => (hv.2 k).2
  refine contra hc hv (offBurst (by linarith) hs1 (by linarith) hT0 hT1 hT2) hlt ?_
  exact burst_online hf hpos k0.1 rfl k1.1 rfl rfl rfl (by linarith) hu
    (by show u < _; linarith [show J.release 2 = u + ε from rfl])
    (by show u < _; linarith [show J.release 3 = u + ε from rfl]) hX1 hX2 hX3

theorem a2_branch {S : OnlineScheduler} {ρ : ℝ} (hc : Competitive S ρ)
    {s ε p u : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hp : 1 ≤ 2 * p) (hp1 : p < 1)
    (h0 : (S.run (I2 s ε p)).start 0 = s) (h1 : (S.run (I2 s ε p)).start 1 = u)
    (hu : s + 1 - p ≤ u) (hlt : ρ * (s + 1 + ε) < s + 1 + (1 - p)) : False := by
  have hv2 : Valid (I2 s ε p) := valid2 le_rfl (by linarith) one_pos (by linarith)
  let J : Instance 4 := ⟨![0, s + ε, s + 1 - p, s + 1 - p], ![1, p, p, 1 - p]⟩
  have hv : Valid J := valid4 le_rfl (by linarith) (by linarith) (by linarith) one_pos
    (by linarith) (by linarith) (by linarith)
  obtain ⟨er, es, en⟩ := ext24 (r0 := 0) (r1 := s + ε) (z0 := 1) (z1 := p) (z2 := p)
    (z3 := 1 - p) le_rfl le_rfl
  have k0 := keep_idx S (I2 s ε p) J (by norm_num) (s + 1 - p) hv2 hv er es en 0 0 rfl
    (Or.inl (by rw [h0]; linarith))
  rw [h0] at k0
  have hf := S.feasible J hv
  have hJ1 : s + 1 - p ≤ (S.run J).start 1 := by
    by_contra hc'
    push Not at hc'
    have := (keep_idx S (I2 s ε p) J (by norm_num) (s + 1 - p) hv2 hv er es en 1 1 rfl
      (Or.inr hc')).1
    rw [h1] at this; linarith
  have r2 := hf.1 2; have r3 := hf.1 3
  have hpos : ∀ k, 0 < J.size k := fun k => (hv.2 k).2
  refine contra hc hv (offA2 (by linarith) (by linarith) hp1.le (by linarith) hε.le) hlt ?_
  exact late_online (b1 := s + 1 - p) (b2 := s + 1 - p) (b3 := s + 1 - p) hf hpos k0.1 rfl
    hJ1 r2 r3 (by linarith) (by linarith) (by linarith)
    (by show _ ≤ _ + p; linarith) (by show _ ≤ _ + p; linarith)
    (by show _ ≤ _ + (1 - p); linarith)
    (by show _ ≤ _ + p + p; linarith) (by show _ ≤ _ + p + p; linarith)
    (by show _ ≤ _ + p + (1 - p); linarith) (by show _ ≤ _ + p + (1 - p); linarith)
    (by show _ ≤ _ + p + (1 - p); linarith) (by show _ ≤ _ + p + (1 - p); linarith)

/-- The three-job state of case C: `J2` of size `q` released at `τ + ε`. -/
abbrev I3 (s ε p q τ : ℝ) : Instance 3 := ⟨![0, s + ε, τ + ε], ![1, p, q]⟩

theorem c2_branch {S : OnlineScheduler} {ρ : ℝ} (hc : Competitive S ρ)
    {s ε p q τ x u3 : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q) (hsτ : s < τ)
    (h0 : (S.run (I3 s ε p q τ)).start 0 = s) (h1 : (S.run (I3 s ε p q τ)).start 1 = u3)
    (h2 : (S.run (I3 s ε p q τ)).start 2 = x)
    (hx : x < s + 1 - q) (hxτ : τ + ε ≤ x) (hu3 : s + 1 - p ≤ u3) (hsp : s < s + 1 - p)
    (hcase : u3 < x ∨ s + q + ε ≤ x) (hτp : τ ≤ s + p) (hB1 : 1 ≤ s + p + q)
    (h2q : 2 * q ≤ 1) (hqp : q ≤ p) (hq1 : 1 - p ≤ q)
    (hlt : ρ * (s + p + q + ε) < s + p + 2 * q) : False := by
  have hv3 : Valid (I3 s ε p q τ) :=
    valid3 le_rfl (by linarith) (by linarith) one_pos hp hq
  let J : Instance 4 := ⟨![0, s + ε, τ + ε, x + ε], ![1, p, q, s + p + q - x]⟩
  have hv : Valid J := valid4 le_rfl (by linarith) (by linarith) (by linarith) one_pos
    hp hq (by linarith)
  obtain ⟨er, es, en⟩ := ext34 (r0 := 0) (r1 := s + ε) (r2 := τ + ε) (z0 := 1) (z1 := p)
    (z2 := q) (z3 := s + p + q - x) (le_refl (x + ε))
  have k0 := keep_idx S (I3 s ε p q τ) J (by norm_num) (x + ε) hv3 hv er es en 0 0 rfl
    (Or.inl (by rw [h0]; linarith))
  have k2 := keep_idx S (I3 s ε p q τ) J (by norm_num) (x + ε) hv3 hv er es en 2 2 rfl
    (Or.inl (by rw [h2]; linarith))
  rw [h0] at k0; rw [h2] at k2
  have hf := S.feasible J hv
  have r3 : x + ε ≤ (S.run J).start 3 := hf.1 3
  have hpos : ∀ k, 0 < J.size k := fun k => (hv.2 k).2
  refine contra hc hv (offC2 (T := s + p + q + ε) (by linarith) hτp hq.le (by linarith) le_rfl (by linarith)) hlt ?_
  by_cases hux : u3 < x
  · have k1 := keep_idx S (I3 s ε p q τ) J (by norm_num) (x + ε) hv3 hv er es en 1 1 rfl
      (Or.inl (by rw [h1]; linarith))
    rw [h1] at k1
    exact c2a_online (p := p) (q := q) (L := s + p + q - x) hf hpos k0.1 rfl rfl rfl rfl k2.1 (by rw [k1.1]; exact hu3)
      (by rw [k1.1]; exact hux) hx (by linarith) hsp (by linarith)
  · have hvx : s + q + ε ≤ x := hcase.resolve_left hux
    have h1x : x ≤ (S.run J).start 1 := by
      by_contra hc'
      push Not at hc'
      have := (keep_idx S (I3 s ε p q τ) J (by norm_num) (x + ε) hv3 hv er es en 1 1 rfl
        (Or.inr (by linarith))).1
      rw [h1] at this; exact hux (by linarith)
    exact c2b_online (p := p) (q := q) (L := s + p + q - x) hf hpos k0.1 rfl rfl rfl rfl k2.1 h1x hx (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem c3_branch {S : OnlineScheduler} {ρ : ℝ} (hc : Competitive S ρ)
    {s ε p q τ x u3 H : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q) (hsτ : s < τ)
    (h0 : (S.run (I3 s ε p q τ)).start 0 = s) (h1 : (S.run (I3 s ε p q τ)).start 1 = u3)
    (h2 : (S.run (I3 s ε p q τ)).start 2 = x)
    (hx : s + 1 - q ≤ x) (hu3 : s + 1 - p ≤ u3) (hq1 : 1 - p ≤ q) (hqp : q ≤ p) (hq1' : q < 1)
    (hH1 : 1 ≤ H) (hHτ : τ + q ≤ H) (hHB : H ≤ s + p + q) (hsp1 : s + p < 1)
    (hlt : ρ * (H + ε) < s + 1 + (H - s - p)) : False := by
  have hv3 : Valid (I3 s ε p q τ) :=
    valid3 le_rfl (by linarith) (by linarith) one_pos hp hq
  let J : Instance 4 := ⟨![0, s + ε, τ + ε, s + 1 - q], ![1, p, q, H - s - p]⟩
  have hv : Valid J := valid4 le_rfl (by linarith) (by linarith) (by linarith) one_pos
    hp hq (by linarith)
  obtain ⟨er, es, en⟩ := ext34 (r0 := 0) (r1 := s + ε) (r2 := τ + ε) (z0 := 1) (z1 := p)
    (z2 := q) (z3 := H - s - p) (le_refl (s + 1 - q))
  have k0 := keep_idx S (I3 s ε p q τ) J (by norm_num) (s + 1 - q) hv3 hv er es en 0 0 rfl
    (Or.inl (by rw [h0]; linarith))
  rw [h0] at k0
  have hJ1 : s + 1 - p ≤ (S.run J).start 1 := by
    by_contra hc'
    push Not at hc'
    have := (keep_idx S (I3 s ε p q τ) J (by norm_num) (s + 1 - q) hv3 hv er es en 1 1 rfl
      (Or.inr (by linarith))).1
    rw [h1] at this; linarith
  have hJ2 : s + 1 - q ≤ (S.run J).start 2 := by
    by_contra hc'
    push Not at hc'
    have := (keep_idx S (I3 s ε p q τ) J (by norm_num) (s + 1 - q) hv3 hv er es en 2 2 rfl
      (Or.inr hc')).1
    rw [h2] at this; linarith
  have hf := S.feasible J hv
  have r3 : s + 1 - q ≤ (S.run J).start 3 := hf.1 3
  have hpos : ∀ k, 0 < J.size k := fun k => (hv.2 k).2
  refine contra hc hv (offC3 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)) hlt ?_
  exact late_online hf hpos k0.1 rfl hJ1 hJ2 r3 (by linarith) (by linarith) (by linarith)
    (by show _ ≤ _ + p; linarith) (by show _ ≤ _ + q; linarith) le_rfl
    (by show _ ≤ _ + p + q; linarith) (by show _ ≤ _ + p + q; linarith)
    (by show _ ≤ _ + p + (H - s - p); linarith) (by show _ ≤ _ + p + (H - s - p); linarith)
    (by show _ ≤ _ + q + (H - s - p); linarith) (by show _ ≤ _ + q + (H - s - p); linarith)

end Makespan3.OnlineLowerProof

namespace Makespan3.OnlineLowerProof

/-! ### Constants -/

theorem consts {a : ℝ} (ha : RootA a) : ∃ p : ℝ,
    36/100 < a ∧ a < 37/100 ∧ p = a + a * p ∧ 1/2 ≤ p ∧ p < 3/5 ∧
    p * (a/2 + p) = 1 - p ∧ (a + a^2)/2 + 2 * p * ((a + a^2)/2 + p) = 1 + a/2 ∧
    1 - p = a * (1 + a/2) ∧ a * ((a + a^2)/2) = 3 * a - 1 ∧ (a + a^2)/2 + p < 1 := by
  obtain ⟨ha0, ha1, hcub⟩ := ha
  have hne : (1 - a) ≠ 0 := by intro h; linarith
  obtain ⟨p, hpdef⟩ : ∃ p, p = a / (1 - a) := ⟨_, rfl⟩
  refine ⟨p, ha0, ha1, ?_⟩
  have hp' : p * (1 - a) = a := by rw [hpdef]; exact div_mul_cancel₀ a hne
  have hpos : (0:ℝ) < (1 - a) ^ 2 := by positivity
  have ident : ∀ E : ℝ, (1 - a) ^ 2 * E = 0 → E = 0 := fun E h =>
    (mul_eq_zero.1 h).resolve_left hpos.ne'
  have i1 : p * (a/2 + p) - (1 - p) = 0 := ident _ (by
    linear_combination (-(a^2 + 2*a*p - a - 2*p - 2)/2) * hp' + (-1/2) * hcub)
  have i2 : (a + a^2)/2 + 2 * p * ((a + a^2)/2 + p) - (1 + a/2) = 0 := ident _ (by
    linear_combination (-a^3 - 2*a*p + 3*a + 2*p) * hp' + (-a/2 - 1/2) * hcub)
  have i3 : (1 - a) * ((1 - p) - a * (1 + a/2)) = 0 := by
    linear_combination (-1) * hp' + (1/2) * hcub
  have i3' : (1 - p) - a * (1 + a/2) = 0 := (mul_eq_zero.1 i3).resolve_left hne
  have hlo : 1/2 ≤ p := by
    by_contra h; push Not at h
    have : p * (1 - a) < 1/2 * (1 - a) := mul_lt_mul_of_pos_right h (by linarith)
    linarith
  have hhi : p < 3/5 := by
    by_contra h; push Not at h
    have : 3/5 * (1 - a) ≤ p * (1 - a) := mul_le_mul_of_nonneg_right h (by linarith)
    linarith
  have ha2 : a ^ 2 < 37/100 * a := by nlinarith
  refine ⟨by linear_combination hp', hlo, hhi, by linarith, by linarith, by linarith,
    by linear_combination (1/2) * hcub, by nlinarith⟩

/-- With `ε = (1+a-ρ)/4`, an online completion of `(1+a) Y` beats `ρ (Y + ε)`. -/
theorem final {a ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ1 : 1 ≤ ρ) (hρ : ρ < 1 + a)
    {X Y : ℝ} (hY : 1 ≤ Y) (hX : (1 + a) * Y ≤ X) : ρ * (Y + (1 + a - ρ) / 4) < X := by
  have hd : 0 < 1 + a - ρ := by linarith
  have h1 : ρ * ((1 + a - ρ) / 4) < 1 + a - ρ := by nlinarith
  have h2 : 1 + a - ρ ≤ (1 + a - ρ) * Y := by nlinarith
  have h3 : ρ * (Y + (1 + a - ρ) / 4) = ρ * Y + ρ * ((1 + a - ρ) / 4) := by ring
  have h4 : (1 + a) * Y = ρ * Y + (1 + a - ρ) * Y := by ring
  linarith

end Makespan3.OnlineLowerProof

open Makespan3 Makespan3.OnlineLowerProof in
theorem solution : Makespan3.OnlineLower := by
  intro a ha S ρ hc
  obtain ⟨p, ha0, ha1, hp, hp12, hp35, hI1, hI2, hI3, hI4, hspp⟩ := consts ha
  by_contra hρ
  push Not at hρ
  have hap : 0 < a * p := mul_pos (by linarith) (by linarith)
  have hpa : a < p := by linarith
  -- Round 1: a single unit job at time `0`.
  let I1 : Instance 1 := ⟨![0], ![1]⟩
  have hv1 : Valid I1 := ⟨by norm_num, fun j => by fin_cases j; exact ⟨le_rfl, one_pos⟩⟩
  obtain ⟨s, hs⟩ : ∃ s, (S.run I1).start 0 = s := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by have := (S.feasible I1 hv1).1 0; rw [hs] at this; exact this
  have hs1 : s + 1 ≤ ρ * 1 := by have := hc 1 I1 hv1 1 off1 0; rw [hs] at this; exact this
  have hρ1 : 1 ≤ ρ := by linarith
  have hsa : s < a := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (1 + a - ρ) / 4 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hεa : ε ≤ a / 4 := by rw [hεdef]; linarith
  have hfin : ∀ X Y, 1 ≤ Y → (1 + a) * Y ≤ X → ρ * (Y + ε) < X := fun X Y hY hX => by
    rw [hεdef]; exact final (by linarith) (by linarith) hρ1 hρ hY hX
  -- Round 2: the start of `J0` survives the arrival of `J1` at `s + ε`.
  have hI2s : ∀ z, 0 < z → (S.run (I2 s ε z)).start 0 = s := by
    intro z hz
    obtain ⟨er, es, en⟩ := ext12 (r0 := 0) (z0 := 1) (r1 := s + ε) (z1 := z)
      (le_refl (s + ε))
    have := keep_idx S I1 (I2 s ε z) (by norm_num) (s + ε) hv1
      (valid2 le_rfl (by linarith) one_pos hz) er es en 0 0 rfl (Or.inl (by rw [hs]; linarith))
    rw [hs] at this; exact this.1
  by_cases hB : (a + a^2) / 2 ≤ s
  · -- Case B: `J0` started late; `J1` has size `1 - s`.
    have hz : 0 < 1 - s := by linarith
    obtain ⟨u, hu⟩ : ∃ u, (S.run (I2 s ε (1 - s))).start 1 = u := ⟨_, rfl⟩
    have hv2 : Valid (I2 s ε (1 - s)) := valid2 le_rfl (by linarith) one_pos hz
    by_cases hud : s + a ≤ u
    · refine contra hc hv2 (offB1 (s := s) (ε := ε) (by linarith) hε.le)
        (hfin (1 + a) 1 le_rfl (by linarith)) ⟨1, ?_⟩
      rw [hu]; show 1 + a ≤ u + (1 - s); linarith
    · push Not at hud
      have hprod : a * ((a + a^2) / 2) ≤ a * s := mul_le_mul_of_nonneg_left hB (by linarith)
      exact burst_branch (w := 2 - s - u) (X := 3 - s - a) (T := 2 - s + ε) hc hs0 hε
        (by linarith) hz (by linarith) (hI2s _ hz) hu (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (hfin _ _ (by linarith) (by linarith))
  · push Not at hB
    have hz : 0 < p := by linarith
    obtain ⟨u, hu⟩ : ∃ u, (S.run (I2 s ε p)).start 1 = u := ⟨_, rfl⟩
    have h0 := hI2s p hz
    have hv2 : Valid (I2 s ε p) := valid2 le_rfl (by linarith) one_pos hz
    by_cases hu1 : u < s + 1 - p
    · -- Cases A1 and C1: `J1` started early.
      exact burst_branch (w := 1 + p - u) (X := 1 + 2 * p) (T := 1 + p + ε) hc hs0 hε
        (by linarith) hz (by linarith) h0 hu (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (hfin _ _ (by linarith) (by linarith))
    push Not at hu1
    by_cases hA : s ≤ a / 2
    · -- Case A2.
      have hprod : a * s ≤ a * (a / 2) := mul_le_mul_of_nonneg_left hA (by linarith)
      exact a2_branch hc hs0 hε (by linarith) (by linarith) h0 hu hu1
        (hfin _ _ (by linarith) (by linarith))
    push Not at hA
    -- Case C: `J2` of size `q = p (s + p)` at `min u (s + q) + ε`.
    obtain ⟨q, hqdef⟩ : ∃ q, q = p * (s + p) := ⟨_, rfl⟩
    have hps1 : p * (a / 2) ≤ p * s := mul_le_mul_of_nonneg_left hA.le hz.le
    have hps2 : p * s ≤ p * ((a + a^2) / 2) := mul_le_mul_of_nonneg_left hB.le hz.le
    have hsp1 : s + p < 1 := by linarith
    have hps3 : p * (s + p) ≤ p * 1 := mul_le_mul_of_nonneg_left hsp1.le hz.le
    have hq1 : 1 - p ≤ q := by rw [hqdef]; linarith
    have hq2 : s + 2 * q ≤ 1 + a / 2 := by rw [hqdef]; linarith
    have h2q : 2 * q ≤ 1 := by linarith
    have hqp : q ≤ p := by rw [hqdef]; linarith
    have hq0 : 0 < q := by linarith
    have hB1 : 1 ≤ s + p + q := by linarith
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = min u (s + q) := ⟨_, rfl⟩
    have hτu : τ ≤ u := hτ ▸ min_le_left _ _
    have hτv : τ ≤ s + q := hτ ▸ min_le_right _ _
    have hτlo : s + 1 - p ≤ τ := hτ ▸ le_min hu1 (by linarith)
    have hv3 : Valid (I3 s ε p q τ) := valid3 le_rfl (by linarith) (by linarith) one_pos hz hq0
    obtain ⟨er, es, en⟩ := ext23 (r0 := 0) (r1 := s + ε) (z0 := 1) (z1 := p) (r2 := τ + ε)
      (z2 := q) (le_refl (τ + ε))
    have k0 := keep_idx S (I2 s ε p) (I3 s ε p q τ) (by norm_num) (τ + ε) hv2 hv3 er es en
      0 0 rfl (Or.inl (by rw [h0]; linarith))
    rw [h0] at k0
    obtain ⟨u3, hu3⟩ : ∃ u3, (S.run (I3 s ε p q τ)).start 1 = u3 := ⟨_, rfl⟩
    have hu3lo : s + 1 - p ≤ u3 := by
      by_cases h : u3 < τ + ε
      · have := (keep_idx S (I2 s ε p) (I3 s ε p q τ) (by norm_num) (τ + ε) hv2 hv3 er es en
          1 1 rfl (Or.inr (by rw [hu3]; exact h))).1
        rw [hu3, hu] at this; linarith
      · linarith
    obtain ⟨x, hx⟩ : ∃ x, (S.run (I3 s ε p q τ)).start 2 = x := ⟨_, rfl⟩
    have hxτ : τ + ε ≤ x := by
      have := (S.feasible _ hv3).1 2; rw [hx] at this; exact this
    by_cases hxT : x < s + 1 - q
    · -- Case C2.
      have hcase : u3 < x ∨ s + q + ε ≤ x := by
        by_cases huv : u ≤ s + q
        · have hτe : τ = u := hτ.trans (min_eq_left huv)
          have := (keep_idx S (I2 s ε p) (I3 s ε p q τ) (by norm_num) (τ + ε) hv2 hv3 er es en
            1 1 rfl (Or.inl (by rw [hu]; linarith))).1
          rw [hu3, hu] at this
          left; linarith
        · push Not at huv
          have hτe : τ = s + q := hτ.trans (min_eq_right huv.le)
          right; linarith
      have hid : (1 + a) * (s + p + q) = s + p + 2 * q := by
        rw [hqdef]; linear_combination (-(s + p)) * hp
      exact c2_branch hc hs0 hε hz hq0 (by linarith) k0.1 hu3 hx hxT hxτ hu3lo (by linarith)
        hcase (by linarith) hB1 h2q hqp hq1 (hfin _ _ hB1 hid.le)
    · -- Case C3.
      push Not at hxT
      obtain ⟨H, hH⟩ : ∃ H, H = max 1 (τ + q) := ⟨_, rfl⟩
      have hH1 : 1 ≤ H := hH ▸ le_max_left _ _
      have hHτ : τ + q ≤ H := hH ▸ le_max_right _ _
      have hHB : H ≤ s + p + q := hH ▸ max_le hB1 (by linarith)
      have hH2 : H ≤ 1 + a / 2 := hH ▸ max_le (by linarith) (by linarith)
      have hprod : a * H ≤ a * (1 + a / 2) := mul_le_mul_of_nonneg_left hH2 (by linarith)
      exact c3_branch hc hs0 hε hz hq0 (by linarith) k0.1 hu3 hx hxT hu3lo hq1 hqp
        (by linarith) hH1 hHτ hHB hsp1 (hfin _ _ hH1 (by linarith))
