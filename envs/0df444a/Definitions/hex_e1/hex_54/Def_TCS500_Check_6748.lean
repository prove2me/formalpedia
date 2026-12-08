-- Prove2me | Definitions.hex_e1.hex_54.Def_TCS500_Check_6748
-- name    : TCS500_Check_6748
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:16.944015+00:00
-- url     : https://prove2.me/theorems/e1541ecd-eee1-590f-b496-b41ccc4f681a
-- title:
--   TCS-6748 · Boolean decision-Holant dichotomy
-- statement:
--   Classify the polynomial-time solvable Boolean decision-Holant problems for all fixed finite families of Boolean relations. More precisely, under $\mathrm{P}\ne\mathrm{NP}$, determine the entire characteristic function
--
--   $$
--   \chi_{\mathrm H}(\mathcal F)=\begin{cases}1,&\operatorname{DecHolant}(\mathcal F)\in\mathrm{P},\\0,&\operatorname{DecHolant}(\mathcal F)\notin\mathrm{P},\end{cases}
--   $$
--
--   with absolute error at most $1/100$ at every finite family $\mathcal F$. The answer must give a substantive structural criterion on the allowed relations, with algorithms and complementary lower bounds, rather than merely restating the definition of polynomial-time solvability. The model is the source’s Boolean edge-CSP interpretation of decision Holant, specified below.
--
--   ### Definitions and conventions
--
--   A Boolean relation of arity $r\geq1$ is a subset $R\subseteq\{0,1\}^r$, equivalently its zero-one indicator function $f_R$. A signature family $\mathcal F$ is a finite ordered list of such relations given by their full finite truth tables; empty relations and the empty family are allowed. For each decision problem the family and all arities are fixed before inputs are supplied. Arbitrarily large fixed arities are covered across the classification.
--
--   A signature grid is a finite undirected loopless multigraph $G=(V,E)$, together with a label $R_v\in\mathcal F$ at each vertex and an ordering $(e_{v,1},\ldots,e_{v,r_v})$ of its incident edges, where $r_v$ equals the arity of $R_v$. Parallel edges are permitted and are separate variables. The graph need not be planar or bipartite. Each edge has two distinct endpoints and appears exactly once at each endpoint. The incidence order is part of the input, since relations need not be symmetric. This is the explicit convention of Definitions 1–3 in the cited edge-CSP paper: a variable is in exactly two distinct constraint scopes, without a repeated coordinate within one scope.
--
--   A Boolean assignment is a map $\sigma:E\to\{0,1\}$. It is satisfying when $(\sigma(e_{v,1}),\ldots,\sigma(e_{v,r_v}))\in R_v$ for every vertex. Define
--
--   $$
--   H_{\mathcal F}(G)=\sum_{\sigma:E\to\{0,1\}}\prod_{v\in V} f_{R_v}(\sigma(e_{v,1}),\ldots,\sigma(e_{v,r_v})).
--   $$
--
--   The task $\operatorname{DecHolant}(\mathcal F)$ accepts exactly the grids with $H_{\mathcal F}(G)>0$. It asks for one yes/no answer, not the number or a list of satisfying assignments. The empty graph has value one, by the empty-product convention. A grid containing an empty relation is unsatisfiable. Nullary indicators, if included, can be processed separately: zero rejects the instance and one is deleted, so restricting the signature tables to positive arities loses no tractability class.
--
--   Encode the numbers of vertices and edges in unary; list binary endpoint indices for each numbered edge, the fixed-family index at each vertex, and its ordered list of edge indices. Let $N$ be total bit length. Validity of the encoding is checked in polynomial time; malformed strings are rejected. A polynomial-time algorithm is a deterministic multitape Turing machine that halts with the correct answer on every input in at most $C(N+1)^k$ bit steps, for positive constants $C,k$ depending on $\mathcal F$. There is no randomness, oracle or advice. Programs may depend on the fixed family, and no common running-time exponent across all families is requested.
--
--   No unary relation, pinning constant, equality relation, edge weight or graph restriction is freely added to $\mathcal F$. The at-most-two-occurrences decision model used in the survey has the same complexity under this scope convention: remove unused variables, take two copies of the instance, and identify corresponding variables that occurred only once. This gives exactly two occurrences and preserves satisfiability without new relations. The target does not impose a uniform input-template algorithm or require a polynomial-time procedure for recognizing the tractable families from their truth tables.
--
--   Use the shared definitions of [P and NP](https://vaclavrozhon.github.io/atlas/definitions.html#p-np). Every fixed-family problem above is in NP, with the edge assignment as certificate. NP-hardness, when used in the classification, means deterministic polynomial-time many-one reductions from every language in NP; NP-complete means both NP-hard and in NP. This is an explicit reduction convention. The separation assumption makes a tractability classification nontrivial; if $\mathrm{P}=\mathrm{NP}$, the function is identically one. A rational answer within $1/100$ of a zero-one value determines that value, but the requested result is the structural description of the whole function, not numerical experiments on selected families.
--
--   Shared definitions for this card include [Input encodings and size parameters](https://vaclavrozhon.github.io/atlas/definitions.html#encoding), [Uniform computation and bit cost](https://vaclavrozhon.github.io/atlas/definitions.html#bit-model), [Languages, P, NP and coNP](https://vaclavrozhon.github.io/atlas/definitions.html#p-np), [Decision and search reductions](https://vaclavrozhon.github.io/atlas/definitions.html#reductions), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Give a complete mathematically correct proof checked in Lean of an exhaustive structural characterization of $\chi_{\mathrm H}$ with the stated absolute $1/100$ accuracy, under the explicit $\mathrm{P}\ne\mathrm{NP}$ hypothesis. Prove correct polynomial-time decision algorithms for every family assigned one and a matching exclusion of polynomial time for every family assigned zero; NP-hardness under the stated reductions is a sufficient exclusion. The result must cover all finite Boolean signature families, including arbitrary delta-matroid relations, with the graph and occurrence conventions above. A characterization cannot simply rename the existence of a polynomial-time machine. Classifying only symmetric signatures, only even delta-matroids, planar inputs, weighted counting, or a language enlarged by freely available unary signatures does not answer the full question. If additional complexity cases arise instead of the expected polynomial-time/NP-complete dichotomy, identify and justify them rather than asserting that every nontractable case is NP-complete without proof.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `classify : (σ : TCS500.Full.D.Sig) → TCS500.Full.D.Rel σ Bool → ℝ`. Import `Definitions.Def_TCS500_Check_6748` and use `TCS500_Check_6748 classify` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-6748, Boolean decision-Holant dichotomy. https://vaclavrozhon.github.io/atlas/index.html#TCS-6748
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Databases.lean
--   Reference: On the Complexity of Holant Problems Chapter 6, pp. 159–177; §2 defines signature grids, and §3 pp. 163–165 asks for the Boolean decision classification and records the delta-matroid boundary. https://doi.org/10.4230/DFU.Vol7.15301.159

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

def TCS500_Check_6748 (classify : (σ : TCS500.Full.D.Sig) → TCS500.Full.D.Rel σ Bool → ℝ) : Prop :=
  TCS500.Full.D.holant classify


