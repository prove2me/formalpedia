-- Prove2me | Definitions.hex_e2.hex_a2.Def_P06_ImplicationCubeModel
-- name    : P06_ImplicationCubeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:18:32.027928+00:00
-- url     : https://prove2.me/theorems/e2a25d86-fa80-5d0b-a2a7-7d3b2cccc085
-- title:
--   Exact violation sets in directed implication graphs with pinned vertices
-- statement:
--   A graph has finite vertex and edge-slot types, source and destination maps, and designated high and low vertices. A Boolean assignment must make high true and low false. A slot is violated exactly when its tail is true and its head false. Attainable T requires exactly T to be violated. Clear T forbids a path after deleting T from any positive pin (high or a tail of T) to any negative pin (low or a head of T), including a path of length zero. Full S requires every nonempty subset of S to be attainable. Tests S checks singletons and distinct pairs. A raw-free polynomial has only edge and Boolean-axiom source variables. Native substitutions are u(1−v) for an edge and u²−u for a vertex, using constants at the pins and indeterminates elsewhere. RawFree requires ordinary polynomial identities at zero and under native substitution.
-- source:
--   New formalization of P06:v3:20261218T055545Z:01, commit b0cabd4c9c988bea04a523827d0f9cbd202de297, research-archive/math-seats/live/2026-12-18/P06-20261218T055545Z.jsonl, proof paragraphs 1–3. The coordinate-cube degree argument uses the published P06_ConflictSelectorHierarchy theorem. No general IPS bound, maximum-clique algorithm or complexity estimate is claimed.

import Definitions.hex_15.hex_1a.Def_P06_ConflictSelectorModel
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

namespace ImplicationCube
open MvPolynomial ConflictSelector

structure Graph (V E : Type) where
  high : V
  low : V
  src : E → V
  dst : E → V

variable {V E : Type} (G : Graph V E)

def Exact (T : Finset E) (x : V → Prop) : Prop :=
  x G.high ∧ ¬ x G.low ∧ ∀ e, e ∈ T ↔ x (G.src e) ∧ ¬ x (G.dst e)

def Attainable (T : Finset E) : Prop := ∃ x, Exact G T x

def Pin (b : V) (f : E → V) (T : Finset E) (v : V) : Prop :=
  v = b ∨ ∃ e ∈ T, v = f e

def Kept (T : Finset E) (u v : V) : Prop :=
  ∃ e ∉ T, G.src e = u ∧ G.dst e = v

def Clear (T : Finset E) : Prop :=
  ∀ u v, Pin G.high G.src T u → Pin G.low G.dst T v →
    ¬ Relation.ReflTransGen (Kept G T) u v

def Full (S : Finset E) : Prop := ∀ T ⊆ S, T.Nonempty → Attainable G T

def Tests [DecidableEq E] (S : Finset E) : Prop :=
  (∀ e ∈ S, Attainable G {e}) ∧ (∀ e ∈ S, ∀ f ∈ S, e ≠ f → Attainable G {e, f})

variable [DecidableEq V]

noncomputable def vertex (v : V) : Poly V :=
  if v = G.high then 1 else if v = G.low then 0 else X v

noncomputable def sources : E ⊕ V → Poly V
  | .inl e => vertex G (G.src e) * (1 - vertex G (G.dst e))
  | .inr v => vertex G v ^ 2 - vertex G v

def RawFree (p : Poly (E ⊕ V)) : Prop :=
  eval₂ C (fun _ => (0 : Poly V)) p = 0 ∧ eval₂ C (sources G) p = 1

def Statement : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (S : Finset E),
    (Attainable G S ↔ Clear G S) ∧ (Full G S ↔ Tests G S) ∧
    (Tests G S → ∀ p : Poly (E ⊕ V), RawFree G p →
      OnCube p (S.disjSum (∅ : Finset V)) ∧ S.card ≤ p.totalDegree)

end ImplicationCube


