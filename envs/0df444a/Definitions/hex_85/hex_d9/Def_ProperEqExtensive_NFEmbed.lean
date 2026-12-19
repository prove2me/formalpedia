-- Prove2me | Definitions.hex_85.hex_d9.Def_ProperEqExtensive_NFEmbed
-- name    : ProperEqExtensive_NFEmbed
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T21:48:22.384921+00:00
-- url     : https://prove2.me/theorems/85d9e130-1631-57be-8dac-21f9ff36cb6a
-- title:
--   Normal-form games as extensive-form games
-- statement:
--   Normal-form games viewed as extensive-form games in sequence form.
--
--   Consider a normal-form game with $n$ players, in which player $i$ has the pure strategies $\{0,1,\dots,a_i\}$ and the rational utility $u_i(s)$ at each pure profile $s=(s_1,\dots,s_n)$.
--   1. $\mathrm{nfTFDP}(a)$ is the tree-form decision problem of a player who makes one choice among $a+1$ actions. It has the empty sequence $\varnothing$, one decision point at the root, and one sequence $b^+$ for each action $b$. Its sequence-form polytope is $\{(1,p) : p\in\Delta_{a+1}\}$, a copy of the simplex of mixed strategies.
--   2. $\mathrm{nfEFG}(n,a,u)$ is the extensive-form game in which every player $i$ has the decision problem $\mathrm{nfTFDP}(a_i)$. It has one leaf for each pure profile $s$, with payoffs $u_i(s)$ and last sequences $s_i^+$. Thus the utility of a sequence-form profile $(1,\pi_i)_i$ is the expected utility $\mathbb E_{s\sim\pi}[u_i(s)]$ of the mixed profile $\pi$.
--   3. $\mathrm{nfGame}(n,a,u)$ is the same game as a normal-form game with real utilities $u_i(s)$.
--
--   This embedding lets statements about extensive-form solution concepts, such as quasi-perfect equilibria, be specialized to normal-form games, as in Appendix A of the source.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1 (sequence form, p. 5) and Appendix A (normal-form games as a special case, p. 19).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

noncomputable section

namespace ProperEqExtensive

/-- The tree-form decision problem of a player who makes a single choice among `a + 1` actions:
sequences `0 = ∅` and `b.succ` for the actions `b : Fin (a + 1)`, one decision point at the root. -/
abbrev nfTFDP (a : ℕ) : TFDP where
  m := a + 2
  k := 1
  root := 0
  parent := fun _ => 0
  dec := fun σ => if σ = 0 then none else some 0
  dec_eq_none_iff := by intro σ; split_ifs with h <;> simp [h]
  actions_nonempty := fun j => ⟨1, by simp [Subsingleton.elim j 0]⟩
  depth := fun σ => if σ = 0 then 0 else 1
  depth_lt := by
    intro σ j h
    have hσ : σ ≠ 0 := by intro e; simp [e] at h
    simp [hσ]

/-- A normal-form game with `n` players, player `i` having the pure strategies `Fin (a i + 1)` and
rational utilities `u i s`, viewed as an extensive-form game in sequence form (one leaf per pure
profile `s`, whose last sequences are the chosen actions). -/
abbrev nfEFG (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ) : EFG where
  n := n
  T := fun i => nfTFDP (a i)
  terms := (Finset.univ : Finset (∀ i, Fin (a i + 1))).toList.map
    (fun s => ⟨fun i => u i s, fun i => (s i).succ⟩)

/-- The same game as a normal-form game with real utilities. -/
abbrev nfGame (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ) :
    NFGame (Fin n) (fun i => Fin (a i + 1)) :=
  ⟨fun i s => (u i s : ℝ)⟩

end ProperEqExtensive


