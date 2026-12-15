-- Prove2me | Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction
-- name    : CatalyticLib_Reduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-15T16:40:29.864354+00:00
-- url     : https://prove2.me/theorems/93f2617a-f383-5f88-ba9c-43f8b68f795e
-- title:
--   Logspace-computable functions
-- statement:
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   A function $f$ on bit strings is **logspace computable** if there are a machine $U$ and a constant $k$ such that on every input $w$, started with an empty catalytic tape, $U$ halts within $(|w|+2)^k$ steps with output exactly $f(w)$ and its work head stays on the first $k\,\ell(|w|)$ cells of the work tape.
--
--   With an empty catalytic tape the machine is an ordinary deterministic transducer: a read-only input tape, one binary work tape and a write-only output tape. This is the notion of logspace transducer used for logspace many-one reductions between problems in catalytic logspace.
--
--   **Formalization Note** The same constant $k$ bounds the time exponent and the space; both bounds are monotone in $k$, so nothing is lost. It is the predicate used in the logspace-uniform form of the circuit evaluation theorems, with the machine and constant existentially quantified.
-- source:
--   H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874, Section 2 (definitions of CL and CLP) and the standard closure of logspace classes under logspace many-one reductions (composition by recomputation)

import Mathlib
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates

namespace CatalyticLib

open CatalyticMatching.General

/-- `f` is computable by a deterministic logspace transducer in polynomial time: for some
machine `U` and constant `k`, on every input `w`, started with an empty catalytic tape, `U`
halts within `(|w| + 2) ^ k` steps with output exactly `f w` and its work head on the first
`k * logBudget |w|` cells, where `logBudget n = Nat.log 2 (n + 2) + 1`. With an empty
catalytic tape the machine is an ordinary transducer: read-only input, one binary work tape,
write-only output. This is `CatalyticNC2.LogspaceComputes U k f` for some `U` and `k`. -/
def LogspaceComputable (f : List Bool → List Bool) : Prop :=
  ∃ (U : Machine) (k : ℕ), ∀ w : List Bool,
    CatalyticNC2.Evaluates U w [] (f w) (k * logBudget w.length) ((w.length + 2) ^ k)

end CatalyticLib


