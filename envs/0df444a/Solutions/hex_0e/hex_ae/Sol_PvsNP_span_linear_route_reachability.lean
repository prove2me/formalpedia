-- Prove2me | solution 1 for PvsNP.span_linear_route_reachability
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:41:07.532072+00:00
-- url     : https://prove2.me/submissions/0fb2c465-e32d-4635-a1d1-ecff1a8f7045

import Mathlib

set_option autoImplicit false

theorem solution {F V Q : Type*} [Field F] [AddCommGroup V]
    [Module F V] [DecidableEq Q]
    (route : ℕ → Q → Bool → Q) (step : ℕ → Bool → V →ₗ[F] V) (initial : Q → Set V)
    (reachable : ℕ → Q → Set V) (summarized : ℕ → Q → Submodule F V)
    (reachStart : ∀ q, reachable 0 q = initial q)
    (summaryStart : ∀ q, summarized 0 q = Submodule.span F (initial q))
    (reachAdvance : ∀ n q, reachable (n + 1) q = ⋃ p, ⋃ bit,
      if route n p bit = q then step n bit '' reachable n p else ∅)
    (summaryAdvance : ∀ n q, summarized (n + 1) q = ⨆ p, ⨆ bit,
      if route n p bit = q then (summarized n p).map (step n bit) else ⊥) :
    ∀ n q, Submodule.span F (reachable n q) = summarized n q := by
  intro n
  induction n with
  | zero =>
      intro q
      rw [reachStart, summaryStart]
  | succ n ih =>
      intro q
      rw [reachAdvance, summaryAdvance]
      simp only [Submodule.span_iUnion]
      refine iSup_congr fun p => iSup_congr fun bit => ?_
      by_cases routed : route n p bit = q
      · rw [if_pos routed, if_pos routed, ← Submodule.map_span, ih]
      · simp [routed]

#print axioms solution
