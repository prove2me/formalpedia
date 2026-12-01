-- Prove2me | solution 5 for StudentTeacher976.Adaptivity.verifiable_search_has_admissible_game
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:05:48.048356+00:00
-- url     : https://prove2.me/submissions/265a16b0-0e81-42b0-8557-ce0f47e5eb2a

import Theorems.hex_9c.hex_7b.Thm_StudentTeacher976_Adaptivity_refutable_game_lower_bound_requires_non_sigma_graph
import Theorems.hex_0d.hex_6e.Thm_StudentTeacher976_Adaptivity_delta_boolean_closure
import Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.GraphLowerBoundConnection
open QAdvFew.PoQOracle

theorem delta_in_sigma (i : ℕ) (L : Language) (hL : L∈Delta i) : L∈Sigma (i+1) := by
  obtain ⟨O,M,p,hO,ht,he⟩ := hL
  have h := clocked_oracle_language_in_next_level i O hO M p
  have heq : L={x : Word | M.result O x (p.eval x.length)=some true} := Set.ext he
  rwa [←heq] at h

theorem membership (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y,s=tup [x,y] ∧ R x y}∈Delta i)
    (htotal : ∀ x,∃ y,R x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,R x y → y.length ≤ b.eval x.length)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) : R∈ST i r q := by
  classical
  let L : Language := {s | ∃ x y,s=tup [x,y] ∧ R x y}
  have hgraph : L∈Sigma (i+1) := delta_in_sigma i L hR
  have hco : Lᶜ∈Sigma (i+1) := delta_in_sigma i Lᶜ (delta_boolean_closure i L L hR hR).1
  have hrpos : ∀ n,1 ≤ resource r n := by
    intro n
    obtain ⟨ε,hε,hb⟩ := hr.2.2.2
    exact (hb _ (by omega : 0 < max 1 n)).1
  have hqpos : ∀ n,1 ≤ resource q n := by
    intro n
    exact hq.2.1 _ (by omega : 0 < max 1 n)
  have hevent : ∃ N : ℕ,∀ n,N ≤ n → 2 ≤ resource r n := by
    obtain ⟨N,hN⟩ := hr.2.2.1 1
    refine ⟨N,?_⟩
    intro n hn
    exact Nat.succ_le_of_lt (hN (max 1 n) (hn.trans (Nat.le_max_right 1 n)))
  by_contra hnot
  exact (refutable_game_lower_bound_requires_non_sigma_graph i R b htotal hbound hco
    r q hr.1 hq.1 hrpos hqpos hevent hnot) hgraph
end StudentTeacher976.Adaptivity.GraphLowerBoundConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y,s=tup [x,y] ∧ R x y}∈Delta i)
    (htotal : ∀ x,∃ y,R x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,R x y → y.length≤b.eval x.length)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    R∈ST i r q := GraphLowerBoundConnection.membership i R hR htotal b hbound r q hr hq
end
