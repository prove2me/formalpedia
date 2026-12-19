-- Prove2me | Definitions.hex_42.hex_c6.Def_P06_ANDEncodingTreewidthModel
-- name    : P06_ANDEncodingTreewidthModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:36:11.269315+00:00
-- url     : https://prove2.me/theorems/42c6a30c-55a2-5173-a413-eca864a1434f
-- title:
--   Source graph of an exact AND-output CNF encoding
-- statement:
--   Defines the undirected simple source graph of finite endpoint maps and a finite-tree-decomposition bound for signed-list exact AND-output CNF encodings with separately injective input and output ports.
-- source:
--   Compose the actual source-graph 5b marked-separator theorem with the public converse from marked 2/3 separators to a finite tree decomposition of width at most 4s.

import Definitions.hex_2f.hex_0f.Def_P06_GraphCrossSeparatorModel
import Definitions.hex_d6.hex_2b.Def_P06_MarkedSeparatorConverseModel

namespace ANDEncodingTreewidth

open TreewidthEncoding MarkedIncidence

def sourceGraph {V E : Type*} (s t : E → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e, (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)
  symm := by
    constructor
    intro x y h
    rcases h with ⟨hne, e, he | he⟩
    · exact ⟨hne.symm, e, Or.inr he⟩
    · exact ⟨hne.symm, e, Or.inl he⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

def Statement : Prop :=
  ∀ {V E W C I : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    (s t : E → V) (i : V → W) (o : E → W) (clauses : C → List (W × Bool)),
    Function.Injective i → Function.Injective o → ActualPorts.ExactEncoding s t i o clauses →
    ∀ D : FiniteTreeDecomposition (occurrenceGraph clauses) I,
      ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
        (G : FiniteTreeDecomposition (sourceGraph s t) T),
        G.width ≤ 20 * (D.width + 1) ∧ G.width ≤ 45 * (D.width + 1)

end ANDEncodingTreewidth


