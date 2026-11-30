-- Prove2me | Definitions.hex_96.hex_4c.Def_MetricTSPSublinear_rootedKruskalE
-- name    : MetricTSPSublinear_rootedKruskalE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T12:30:46.54557+00:00
-- url     : https://prove2.me/theorems/964c77cb-fc0a-41eb-b477-86751e6e1b57
-- title:
--   Tie-broken rooted Kruskal forest (explicit edge code)
-- statement:
--   The tie-broken rooted Kruskal forest and Prim exploration, as in `MetricTSPSublinear_rootedKruskal`, but with an explicit edge code: the unordered pair $\{u,v\}$ of points of $\{0,\dots,n-1\}$ gets the code $\min(u,v)\cdot n+\max(u,v)$, and pairs are ordered by the key $(d(u,v),\mathrm{code})$ lexicographically.
--
--   1. `kruskalRooted d R` is the rooted minimum spanning forest $F_{\mathrm{root}}$ produced by Kruskal's algorithm in key order (closed form: a pair is taken iff its endpoints are not connected by pairs of smaller key once all roots are merged).
--   2. `primPath`, `primVerts`, `primRoot` describe Prim's exploration from a vertex until a root is reached.
--
--   **Formalization Note** The explicit code is computable on the distance-oracle machine, unlike a choice-based enumeration of pairs; this matters for statements asserting that a concrete program reproduces these objects exactly.
-- source:
--   Azarmehr–Behnezhad 2026, https://arxiv.org/abs/2611.04283, §3 p.10 (tie-breaking by edge IDs), §5.1 p.15, Claim 9.2 p.35.

import Mathlib
import Definitions.hex_01.hex_59.Def_MetricTSPSublinear_IsRootedMSF

/-! Variant of `Def_MetricTSPSublinear_rootedKruskal` (namespace `MetricTSPSublinear.RootedKruskal`) with the explicit,
RAM-computable edge code `code s(u,v) = min u v * n + max u v` instead of `Fintype.equivFin`; everything else is
literally the same. Do not import together with code depending on the old ordering assumptions. -/

open scoped Classical

namespace MetricTSPSublinear.RootedKruskalE

open Finset MetricTSPSublinear

variable {n : ℕ}

abbrev gr (F : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))

/-- The explicit injective edge code `s(u, v) ↦ min u v * n + max u v` (tie-break of `key`). -/
def code : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v => min (u : ℕ) v * n + max (u : ℕ) v, fun u v => by simp only [min_comm, max_comm]⟩

noncomputable def key (d : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : ℝ ×ₗ ℕ :=
  toLex (DoublingMST.edgeCost d e, code e)

noncomputable def below (d : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
  by classical exact univ.filter fun f => key d f < key d e

def conn (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x y : Fin n) : Prop :=
  (gr (S ∪ R.sym2)).Reachable x y

def rooted (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x : Fin n) : Prop :=
  ∃ r ∈ R, (gr S).Reachable x r

noncomputable def kruskalRooted (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  by classical exact
    univ.filter fun e => ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ conn R (below d e) a b

def vset (v : Fin n) (L : List (Fin n × Fin n)) : Finset (Fin n) :=
  (v :: L.map Prod.snd).toFinset

def pedges (L : List (Fin n × Fin n)) : Finset (Sym2 (Fin n)) :=
  (L.map fun p => s(p.1, p.2)).toFinset

noncomputable def primStep (d : Fin n → Fin n → ℝ) (X : Finset (Fin n)) : Option (Fin n × Fin n) :=
  if h : (X ×ˢ Xᶜ).Nonempty then
    some (Classical.choose (Finset.exists_min_image (X ×ˢ Xᶜ) (fun p => key d s(p.1, p.2)) h))
  else none

noncomputable def primPairs (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (v : Fin n) :
    ℕ → List (Fin n × Fin n)
  | 0 => []
  | k + 1 =>
    if Disjoint (vset v (primPairs d R v k)) R then
      match primStep d (vset v (primPairs d R v k)) with
      | none => primPairs d R v k
      | some p => primPairs d R v k ++ [p]
    else primPairs d R v k

noncomputable def primPath (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (v : Fin n) :
    List (Sym2 (Fin n)) :=
  (primPairs d R v n).map fun p => s(p.1, p.2)

noncomputable def primVerts (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (v : Fin n) :
    List (Fin n) :=
  v :: (primPairs d R v n).map Prod.snd

noncomputable def primRoot (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (v : Fin n) : Fin n :=
  (primVerts d R v).getLast (List.cons_ne_nil _ _)

end MetricTSPSublinear.RootedKruskalE


