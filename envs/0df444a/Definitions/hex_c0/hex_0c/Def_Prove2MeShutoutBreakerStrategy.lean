-- Prove2me | Definitions.hex_c0.hex_0c.Def_Prove2MeShutoutBreakerStrategy
-- name    : Prove2MeShutoutBreakerStrategy
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:12:39.848479+00:00
-- url     : https://prove2.me/theorems/c00cb031-1a7b-5161-abea-8f03fdaf9fa1
-- title:
--   Cioba–Savvas exponential degree lower bound for the shutout game — definitions
-- statement:
--   Maker starts and picks any unclaimed edge. Breaker must have a reply on each reachable turn. The free-star check is applied before each turn and when the game ends. The finite search horizon equals the total number of edges.
-- source:
--   Cioba and Savvas, Shutout, Conjectures 3.2–3.3, https://michailsavvas.github.io/documents/Shutout.pdf

import Mathlib

namespace Prove2MeShutoutBreakerStrategy

abbrev EdgeSet (n : ℕ) := Finset (Sym2 (Fin n))

noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : EdgeSet n := by
  classical
  exact G.edgeFinset

noncomputable def maxDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact Finset.univ.sup (fun v : Fin n => G.degree v)

noncomputable def incidents {n : ℕ} (S : EdgeSet n) (v : Fin n) : ℕ := by
  classical
  exact (S.filter (fun e => v ∈ e)).card

def FreeStar {n : ℕ} (s : ℕ) (M B : EdgeSet n) : Prop :=
  ∃ v : Fin n, s ≤ incidents M v ∧ incidents B v=0

noncomputable def safe {n : ℕ} (E : EdgeSet n) (s : ℕ) :
    ℕ → Bool → EdgeSet n → EdgeSet n → Prop
  | 0, _, M, B => ¬ FreeStar s M B
  | t+1, maker, M, B =>
    let available := E \ (M∪B)
    ¬ FreeStar s M B ∧
      (available = ∅ ∨
        if maker then ∀ e ∈ available, safe E s t false (insert e M) B
        else ∃ e ∈ available, safe E s t true M (insert e B))

def BreakerWins {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  safe (edges G) s (edges G).card true ∅ ∅

noncomputable def degreeRatio (d : ℕ) : ℝ := (d:ℝ)^d/((d:ℝ)+1)^(d+1)

end Prove2MeShutoutBreakerStrategy


