-- Prove2me | Definitions.hex_6f.hex_5d.Def_TCS500_Check_7447
-- name    : TCS500_Check_7447
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:09.346357+00:00
-- url     : https://prove2.me/theorems/6f5d991c-2dec-54ae-81dd-f4c57fc00b38
-- title:
--   TCS-7447 · Minimax sample complexity of proper agnostic online reinforcement learning
-- statement:
--   For proper agnostic online reinforcement learning in the finite episodic model below, determine $N(\Pi,H,\varepsilon)+1$ up to universal constant factors. Supply one function $g$ of the given policy tables, layers, start state, horizon and accuracy, and constants $0<c\le C<\infty$ such that
--
--   $$
--   c\,g(\Pi,H,\varepsilon)\le N(\Pi,H,\varepsilon)+1\le C\,g(\Pi,H,\varepsilon)
--   $$
--
--   for every legal finite instance description and every real $0<\varepsilon<1/2$. Here $N$ is the minimax number of training episodes. This is the TCS500 benchmark’s quantitative finite-state version of the source question.
--
--   ### Definitions and conventions
--
--   An instance description specifies a horizon $H\ge1$, finite nonempty disjoint state layers $S_1,\ldots,S_H$, a designated initial state $s_0$ in $S_1$, a fixed action set {0,1}, and a nonempty finite class $\Pi$ of deterministic policies. A policy is a table assigning one action to every state; the layer identifies time. The learner receives all these tables. The unknown MDP has arbitrary stochastic transitions from layer h to h+1, and a terminal reward in [0,1] whose distribution depends on the last state and action. Earlier rewards are zero. All probability distributions may have arbitrary real probabilities. The value $V(\pi)$ is expected terminal reward from $s_0$.
--
--   Each episode starts afresh at $s_0$ and follows the actual transitions for H steps. The learner observes visited states, chosen actions and the terminal reward. During training it may choose arbitrary randomized actions based on the entire history, including previous episodes. It cannot reset to an intermediate state, sample a chosen transition or inspect the transition/reward tables. There is no computation or policy-evaluation cost restriction: this is statistical complexity with measurable randomized learning rules.
--
--   $N(\Pi,H,\varepsilon)$ is the least nonnegative integer N for which some such rule, after at most N complete episodes, outputs a member $\hat\pi$ of $\Pi$ with $V(\hat\pi)\ge\max_{\pi\in\Pi}V(\pi)-\varepsilon$ with probability at least 2/3, for every MDP on these layers. The layer sets and start state are understood as part of $\Pi$’s description. N is finite, since testing every policy separately is allowed.
--
--   The required answer supplies an explicit expression or structural parameter g of the policy tables, layers, H and $\varepsilon$, and universal constants c,C>0 with $cg\le N+1\le Cg$ for every description. A definition merely repeating the optimization over learners and MDPs is not a determination. The added one handles classes learnable without samples. This narrows the broad characterization request to a specified minimax quantity; dependence on state count is not prohibited in the expression. It fixes proper output, binary actions and terminal rewards rather than silently treating all online RL models as equivalent.
--
--   Shared definitions for this card include [How to read the shared definitions](https://vaclavrozhon.github.io/atlas/definitions.html#conventions).
--
--   ### Answer criterion
--
--   Give a complete Lean-checked characterization by one explicitly described $g$, with matching bounds for $N+1$ and constants independent of the full instance and accuracy. A singleton policy class has $N=0$, so the bounds must cover $N+1=1$ there. Prove the upper bound using episodic online access and a policy in the given class. Prove the lower bound for every allowed learner. The local definitions specify which structural characterizations qualify.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `guess : Atlas500.B.Extended.RLProfile`. Import `Definitions.Def_TCS500_Check_7447` and use `TCS500_Check_7447 guess` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-7447, Minimax sample complexity of proper agnostic online reinforcement learning. https://vaclavrozhon.github.io/atlas/index.html#TCS-7447
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedInteractive.lean
--   Reference: When is Agnostic Reinforcement Learning Statistically Tractable? Abstract and online-versus-generative discussion; this card specifies a quantitative proper-learning variant. https://arxiv.org/abs/2310.06113

import Definitions.hex_db.hex_52.Def_TCS500_B_Interactive

def TCS500_Check_7447 (guess : Atlas500.B.Extended.RLProfile) : Prop :=
  Atlas500.B.Extended.reinforcementLearning guess


