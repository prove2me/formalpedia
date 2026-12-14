-- Prove2me | Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
-- name    : Alimi2026BMG_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:13.034123+00:00
-- url     : https://prove2.me/theorems/bd850732-3a87-5169-a96a-152f166153ea
-- title:
--   Bakers and Millers games with participation costs: utility, PNE, welfare, FIP, cost classes, potential
-- statement:
--   A game has agents of type A, each a baker or a miller (isBaker), locations of type L with a home location, and a cost p a l for agent a at location l. In a profile s : A -> L, nB and nM count the bakers and millers at a location. An agent at home gets -p a home; a baker elsewhere gets nM / nB - p, a miller nB / nM - p (Equation (1)). IsPNE: no agent gains by moving. welfare: the sum of utilities. HasFIP: there is no infinite sequence of improving moves. ValidCosts: costs are nonnegative and the home cost is 0. IsLocationUniformWith c: agent a pays c a at every regular location (LU). IsLAUWith q: everyone pays q at every regular location (LAU). potentialLU: the potential Phi' of Theorem 3, the sum over regular locations of log C(nB + nM, nB) minus the sum of log(1 + c a) over agents away from home.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Section 2 (model) and Theorem 3

import Mathlib

/-!
# Bakers and Millers Game with participation costs

Definitions for M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik,
M. Wunderlich, "Bakers and Millers with Participation Costs", arXiv:2612.15868 (2026).

Agents of type `A` are bakers (`isBaker a = true`) or millers (`isBaker a = false`).
Locations of type `L` contain a distinguished home location `home`. A profile is a map
`s : A → L`. Each agent `a` pays the participation cost `p a l` at location `l`.
-/

set_option autoImplicit false

namespace Alimi2026BMG

open Finset

/-- A Bakers and Millers Game: agent types, the home location and participation costs. -/
structure BMG (A L : Type*) where
  isBaker : A → Bool
  home : L
  p : A → L → ℝ

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

/-- Number of bakers at location `l` in profile `s`. -/
def nB (G : BMG A L) (s : A → L) (l : L) : ℕ :=
  (univ.filter (fun a => G.isBaker a = true ∧ s a = l)).card

/-- Number of millers at location `l` in profile `s`. -/
def nM (G : BMG A L) (s : A → L) (l : L) : ℕ :=
  (univ.filter (fun a => G.isBaker a = false ∧ s a = l)).card

/-- Equation (1): `-p a home` at home; otherwise the ratio of opposite-type to own-type
agents at the agent's location, minus its participation cost there. -/
noncomputable def util (G : BMG A L) (s : A → L) (a : A) : ℝ :=
  if s a = G.home then -G.p a G.home
  else if G.isBaker a = true then (nM G s (s a) : ℝ) / (nB G s (s a) : ℝ) - G.p a (s a)
  else (nB G s (s a) : ℝ) / (nM G s (s a) : ℝ) - G.p a (s a)

/-- Agent `a` moving to `l` is an improving move in profile `s`. -/
def IsImproving (G : BMG A L) (s : A → L) (a : A) (l : L) : Prop :=
  util G s a < util G (Function.update s a l) a

/-- Pure Nash equilibrium: no agent has an improving move. -/
def IsPNE (G : BMG A L) (s : A → L) : Prop :=
  ∀ a : A, ∀ l : L, util G (Function.update s a l) a ≤ util G s a

/-- Utilitarian social welfare. -/
noncomputable def welfare (G : BMG A L) (s : A → L) : ℝ :=
  ∑ a, util G s a

/-- An improvement path: each profile arises from the previous one by an improving move. -/
def IsImprovementStep (G : BMG A L) (s t : A → L) : Prop :=
  ∃ a : A, ∃ l : L, t = Function.update s a l ∧ IsImproving G s a l

/-- Finite improvement property: there is no infinite improvement path. -/
def HasFIP (G : BMG A L) : Prop :=
  ¬ ∃ s : ℕ → A → L, ∀ i : ℕ, IsImprovementStep G (s i) (s (i + 1))

/-- Standing conventions of the paper: costs are nonnegative and the home cost is 0. -/
def ValidCosts (G : BMG A L) : Prop :=
  (∀ a l, 0 ≤ G.p a l) ∧ ∀ a, G.p a G.home = 0

/-- Location-uniform costs with common regular-location cost `c a` for agent `a`. -/
def IsLocationUniformWith (G : BMG A L) (c : A → ℝ) : Prop :=
  ∀ a l, l ≠ G.home → G.p a l = c a

/-- Location-agent-uniform costs: a single cost `q` for all agents at all regular locations. -/
def IsLAUWith (G : BMG A L) (q : ℝ) : Prop :=
  ∀ a l, l ≠ G.home → G.p a l = q

/-- The potential `Φ'` of Theorem 3: the sum over regular locations of the log of the binomial
coefficient `C(nB + nM, nB)`, minus `log (1 + c a)` over agents not at home. -/
noncomputable def potentialLU [Fintype L] (G : BMG A L) (c : A → ℝ) (s : A → L) : ℝ :=
  (∑ l ∈ univ.filter (fun l => l ≠ G.home),
      Real.log ((Nat.choose (nB G s l + nM G s l) (nB G s l) : ℕ) : ℝ)) -
    ∑ a ∈ univ.filter (fun a => s a ≠ G.home), Real.log (1 + c a)

end Alimi2026BMG


