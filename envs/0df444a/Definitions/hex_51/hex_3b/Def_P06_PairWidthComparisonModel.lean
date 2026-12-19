-- Prove2me | Definitions.hex_51.hex_3b.Def_P06_PairWidthComparisonModel
-- name    : P06_PairWidthComparisonModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:52:12.573541+00:00
-- url     : https://prove2.me/theorems/513bbce1-da25-5685-b6a4-dba0ef440430
-- title:
--   Canonical local encoding comparison for exact pairwise AND outputs
-- statement:
--   States a finite incidence-width comparison between an arbitrary exact AND-output CNF and the explicit three-clause-per-edge local encoding.
-- source:
--   Combine the public 20(w+1) source-graph decomposition bound with the public local encoding of incidence width at most max(source width,3).

import Definitions.hex_91.hex_65.Def_P06_LocalANDIncidenceModel

namespace PairWidthComparison
open TreewidthEncoding MarkedIncidence PairLocal

universe u v w z k

def Statement : Prop :=
  ∀ {V : Type u} {E : Type v} {W : Type w} {C : Type z} {I : Type k}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    (s t : E → V) (input : V → W) (output : E → W)
    (encoded : C → List (W × Bool)),
    Function.Injective input → Function.Injective output →
    ActualPorts.ExactEncoding s t input output encoded →
    ∀ D : FiniteTreeDecomposition (occurrenceGraph encoded) I,
      ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
        (localD : FiniteTreeDecomposition (occurrenceGraph (clauses s t)) T),
        localD.width ≤ 20 * (D.width + 1) ∧
        ActualPorts.ExactEncoding s t inputPort outputPort (clauses s t)

end PairWidthComparison


