-- Prove2me | Definitions.hex_13.hex_b2.Def_TCS500_Check_6634
-- name    : TCS500_Check_6634
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:31.732782+00:00
-- url     : https://prove2.me/theorems/13b281ad-4daa-5d0c-850d-b01570689f4b
-- title:
--   TCS-6634 · Randomized metric distortion in social choice
-- statement:
--   Determine $D^\star$, the infimum worst-case distortion of a randomized voting rule that sees every voter’s full ranking of the candidates. Evaluate a rule by the expected total distance from voters to the selected candidate. The same rule must handle every finite election.
--
--   ### Definitions and conventions
--
--   An election $E$ consists of disjoint nonempty finite labeled sets of voters $V$ and candidates $C$, and a strict total order $\succ_v$ on $C$ for each voter. A pseudometric $d$ on $V\cup C$ is consistent when $a\succ_v b$ implies $d(v,a)\le d(v,b)$. Distinct points can coincide, and distance ties can be ranked either way. Write $\operatorname{SC}_d(a)=\sum_{v\in V}d(v,a)$ and $\operatorname{OPT}_d=\min_{a\in C}\operatorname{SC}_d(a)$.
--
--   A rule $f$ maps the full labeled rankings to a lottery on $C$. It has access only to these rankings, may use arbitrary real probabilities and has unrestricted computation. The class includes rules without anonymity, neutrality or incentive-compatibility assumptions. For $D\ge1$, a rule achieves distortion at most $D$ when, for every election and every consistent pseudometric,
--
--   $$
--   \sum_{a\in C}f(E)_a\operatorname{SC}_d(a)\le D\operatorname{OPT}_d.
--   $$
--
--   This requires zero expected cost whenever the optimum is zero. Define $\operatorname{Dist}(f)$ as the infimum of all such $D$, with $\inf\varnothing=+\infty$, and $D^\star=\inf_f\operatorname{Dist}(f)$. The expectation is over the selected candidate. Using average distance divides both sides by the same positive number of voters.
--
--   Shared definitions for this card include [Approximation ratios and rounding](https://vaclavrozhon.github.io/atlas/definitions.html#approximation), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply a real number $a$ and a Lean proof of $|a-D^\star|\le1/100$. For example, prove $\ell\le D^\star\le u$ for explicit endpoints with $u-\ell\le1/50$, and take $a=(\ell+u)/2$. A proof of the exact value also suffices. The tolerance belongs to the benchmark’s answer criterion.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `q : ℝ`. Import `Definitions.Def_TCS500_Check_6634` and use `TCS500_Check_6634 q` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-6634, Randomized metric distortion in social choice. https://vaclavrozhon.github.io/atlas/index.html#TCS-6634
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Games.lean
--   Reference: Metric Distortion for Tournament Voting and Beyond EC 2025 full version, 19 May 2025. Introduction distinguishes unrestricted ranked voting from tournament rules and records the then-current gap; its status numbers are superseded by 2026 work. https://arxiv.org/abs/2505.13630

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

def TCS500_Check_6634 (q : ℝ) : Prop :=
  TCS500.Full.D.distortion q


