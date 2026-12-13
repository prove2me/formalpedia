-- Prove2me | Definitions.hex_a4.hex_7b.Def_TG24D_ok
-- name    : TG24D_ok
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T15:23:07.422481+00:00
-- url     : https://prove2.me/theorems/a47b3d49-f4d0-5745-84ab-9b1f5e4e6644
-- title:
--   Type I port chunk TG24D_ok
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG24D_ok
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_91.hex_23.Def_TG24D_chunk1
import Definitions.hex_26.hex_7b.Def_TG24D_chunk2

open TernaryGoldbach.MinorArcs.SmallG2
open TernaryGoldbach.MinorArcs.T2K


theorem walkA_eq_state : ∀ f n s s',
    walkA_state f n s = some s' → walkA f n s = some (s'.I, s'.J) := by
  intro f
  induction f with
  | zero => intro n s s' h; simp [walkA_state] at h; subst s'; rfl
  | succ f ih =>
    intro n s s' h
    unfold walkA_state at h
    cases hst : stepA n s with
    | none => simp [hst] at h
    | some s1 =>
      rw [hst] at h
      rw [walkA, hst]
      exact ih _ s1 _ h

theorem walkA_append : ∀ f1 f2 n s s1,
    walkA_state f1 n s = some s1 → walkA (f1 + f2) n s = walkA f2 (n + f1) s1 := by
  intro f1
  induction f1 with
  | zero => intro f2 n s s1 h; simp [walkA_state] at h; subst s1; simp
  | succ f1 ih =>
    intro f2 n s s1 h
    unfold walkA_state at h
    cases hst : stepA n s with
    | none => simp [hst] at h
    | some s' =>
      rw [hst] at h
      have hih := ih f2 (n + 1) s' s1 h
      rw [show (f1 + 1) + f2 = (f1 + f2) + 1 by omega]
      change walkA (f1 + f2 + 1) n s = walkA f2 (n + (f1 + 1)) s1
      rw [walkA, hst]
      change walkA (f1 + f2) (n + 1) s' = walkA f2 (n + (f1 + 1)) s1
      rw [hih]
      congr 1
      omega

theorem walkA_state_of_t : ∀ f n s t G I J,
    walkA_t f n s = some (t,G,I,J) → ∃ s1, walkA_state f n s = some s1 ∧
      s1.t = t ∧ s1.G = G ∧ s1.I = I ∧ s1.J = J := by
  intro f
  induction f with
  | zero => intro n s t G I J h; simp [walkA_t] at h; exact ⟨s, by simp [walkA_state]; exact h⟩
  | succ f ih =>
    intro n s t G I J h
    unfold walkA_t at h
    cases hst : stepA n s with
    | none => simp [hst] at h
    | some s' =>
      rw [hst] at h
      obtain ⟨s1, hs1, ht, hG, hI, hJ⟩ := ih _ s' _ _ _ _ h
      refine ⟨s1, ?_, ht, hG, hI, hJ⟩
      rw [walkA_state, hst]
      exact hs1

theorem stepA_freeze : ∀ n s, S0 ≤ n → stepA n (freeze s) = (stepA n s).map freeze := by
  intro n s hn
  unfold stepA
  have h1a : (16 ≤ n ∧ n < S0 ∧ chkAB s.a s.c s.ta s.tc n = false) = False := by
    apply propext; constructor <;> intro h
    · exact (not_lt_of_ge hn) h.2.1
    · exact False.elim h
  have h1b : (16 ≤ n ∧ n < S0 ∧ chkAB 0 0 Tr.nil Tr.nil n = false) = False := by
    apply propext; constructor <;> intro h
    · exact (not_lt_of_ge hn) h.2.1
    · exact False.elim h
  have h3 : ¬ n + 1 < S0 := by omega
  simp only [h1a, h1b, ite_false, h3, ite_false]
  split_ifs with h2a h2b <;> simp_all [freeze]

set_option maxRecDepth 100000 in
theorem walkA_frozen : ∀ f n s, S0 ≤ n → walkA f n s = walkA f n (freeze s) := by
  intro f
  induction f with
  | zero => intro n s hn; rfl
  | succ f ih =>
    intro n s hn
    cases h1 : stepA n s with
    | none =>
      have h2 : stepA n (freeze s) = none := by
        rw [stepA_freeze n s hn, h1]; rfl
      rw [walkA, h1, walkA, h2]
    | some s1 =>
      have h2 : stepA n (freeze s) = some (freeze s1) := by
        rw [stepA_freeze n s hn, h1]; rfl
      rw [walkA, h1, walkA, h2]
      simp only [Option.some.injEq]
      rw [ih (n + 1) s1 (by omega)]

theorem walk_ok : walkA 10000 0 S0s = some (TernaryGoldbach.MinorArcs.SmallG2.Ifin, TernaryGoldbach.MinorArcs.SmallG2.Jfin) := by
  have hc1 : walkA_t 4000 0 S0s = some (S1t, G1, I1, J1) := chunk1t
  have hc2 : walkA 6000 4000 S1 = some (TernaryGoldbach.MinorArcs.SmallG2.Ifin, TernaryGoldbach.MinorArcs.SmallG2.Jfin) := chunk2
  obtain ⟨s1, hs1, ht1, hG1, hI1, hJ1⟩ := walkA_state_of_t 4000 0 S0s S1t G1 I1 J1 hc1
  rw [walkA_append 4000 6000 0 S0s s1 hs1]
  rw [walkA_frozen 6000 4000 s1 (by norm_num [S0])]
  change walkA 6000 4000 ⟨s1.t, s1.G, s1.I, s1.J, .nil, .nil, .nil, 0, 0⟩ = some (TernaryGoldbach.MinorArcs.SmallG2.Ifin, TernaryGoldbach.MinorArcs.SmallG2.Jfin)
  rw [ht1, hG1, hI1, hJ1]
  change walkA 6000 4000 S1 = some (TernaryGoldbach.MinorArcs.SmallG2.Ifin, TernaryGoldbach.MinorArcs.SmallG2.Jfin)
  exact hc2


