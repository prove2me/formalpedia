-- Prove2me | Definitions.hex_f4.hex_b8.Def_PNPMission_Hypotheses
-- name    : PNPMission_Hypotheses
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-11-30T21:22:37.453677+00:00
-- url     : https://prove2.me/theorems/f4b81b3e-c7de-525d-b5fa-d79b1f985ab8
-- title:
--   The MAX-XOROR Gap-Hardness Hypothesis on $\mathcal F$
-- statement:
--   **Hypothesis 1 of the paper** (MAX-XOROR Gap-Hardness Hypothesis on $\mathcal F$). The family $\mathcal F$ consists of the gadget images $\Xi(\Phi)$: $\Phi$ is a MAX NAE-3SAT instance with $m>0$ clauses, each on three distinct variables, and each clause of $\Phi$ is replaced by the four MAX-XOROR clauses of the gadget, with arbitrary signs of the fresh literals, so that $|\Xi(\Phi)|=4m$.
--
--   `GapHardness` asserts that there are rational constants $y,n$ and a function `red` on bit strings such that:
--
--   1. $0\le n<y\le 1$ and $n<0.977\,y$;
--   2. `red` is polynomial-time computable (Mathlib's multi-stack Turing machine model);
--   3. for every CNF formula $\varphi$, `red` maps the encoding of $\varphi$ to the encoding of an instance $\Xi(\Phi)\in\mathcal F$, and
--      - if $\varphi$ is satisfiable, then $\mathrm{OPT}(\Xi(\Phi))\ge y\cdot 4m$;
--      - if $\varphi$ is unsatisfiable, then $\mathrm{OPT}(\Xi(\Phi))\le n\cdot 4m$.
--
--   Here $\mathrm{OPT}$ is the maximum number of clauses satisfied by one assignment. Equivalently, `red` is a polynomial-time many-one reduction from SAT to the promise problem on $\mathcal F$ of distinguishing instances with $\mathrm{OPT}\ge y|\Xi|$ from instances with $\mathrm{OPT}\le n|\Xi|$. The condition $m>0$ excludes the map to the empty instance, which would satisfy both inequalities. The mission proves `GapHardness` $\to$ P = NP; it does not prove `GapHardness`.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L308, Hypothesis 1 (MAX-XOROR Gap-Hardness Hypothesis on F); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_94.hex_59.Def_PNPMission_Complexity
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances

namespace PNPMission

open PNP.Gadget PNP.Semantics

/-- The MAX-XOROR Gap-Hardness Hypothesis on the family `𝓕` of instances `Ξ(Φ)`: there are rational
constants `0 ≤ n < y ≤ 1` with `n < 0.977 y` and a function `red` on bit strings, computable in
polynomial time, that maps (the encoding of) every CNF formula `φ` to (the encoding of) an
instance `Ξ(Φ)` with `m > 0` clauses in `Φ`, all on three distinct variables, such that the optimum
of `Ξ(Φ)` is at least `y·4m` if `φ` is satisfiable and at most `n·4m` otherwise. -/
def GapHardness : Prop :=
  ∃ (y n : ℚ), 0 ≤ n ∧ n < y ∧ y ≤ 1 ∧ n < 977 / 1000 * y ∧
    ∃ red : List Bool → List Bool, PolyTimeComputable red ∧
      ∀ φ : List (List (ℕ × Bool)),
        ∃ (m : ℕ) (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool),
          0 < m ∧ (∀ i, Distinct (Φ i)) ∧
          red (formulaBits φ) = instanceBits (xiList Φ sg) ∧
          (SatCNF φ → ∀ O : ℕ, XiOpt Φ sg O → y * ((4 * m : ℕ) : ℚ) ≤ (O : ℚ)) ∧
          (¬ SatCNF φ → ∀ O : ℕ, XiOpt Φ sg O → (O : ℚ) ≤ n * ((4 * m : ℕ) : ℚ))

end PNPMission


