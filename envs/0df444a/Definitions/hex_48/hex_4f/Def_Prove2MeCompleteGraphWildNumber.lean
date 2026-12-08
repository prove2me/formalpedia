-- Prove2me | Definitions.hex_48.hex_4f.Def_Prove2MeCompleteGraphWildNumber
-- name    : Prove2MeCompleteGraphWildNumber
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:52.242798+00:00
-- url     : https://prove2.me/theorems/484f2551-2acd-5e7a-8aa2-dcea787f817c
-- title:
--   The wild number of complete graphs of order at least 155 — definitions
-- statement:
--   The original graph is complete. A proper minimum coloring assigns distinct colors to incident distinct edges and has the established minimum number of colors for the parity of n. A common unordered edge set W is added to each color graph on the original vertex type, and every resulting graph must be connected.
-- source:
--   Dawkins–Nappo–Tong–Zimbizi, Conjecture 6.1, proved range n≥155, https://arxiv.org/html/2610.22142v1

import Mathlib

namespace Prove2MeCompleteGraphWildNumber

abbrev CompleteEdge (n : ℕ) := (⊤ : SimpleGraph (Fin n)).edgeSet
def colors (n : ℕ) : ℕ := if n%2=0 then n-1 else n

def Proper {n : ℕ} (c : CompleteEdge n → Fin (colors n)) : Prop :=
  ∀ e f, e ≠ f → (∃ v : Fin n, v ∈ e.val ∧ v ∈ f.val) → c e ≠ c f

def ColorConnecting {n : ℕ} (c : CompleteEdge n → Fin (colors n)) (W : Set (Sym2 (Fin n))) : Prop :=
  ∀ i : Fin (colors n), (SimpleGraph.fromEdgeSet
    (W ∪ {e | ∃ f : CompleteEdge n, f.val=e ∧ c f=i})).Connected

end Prove2MeCompleteGraphWildNumber


