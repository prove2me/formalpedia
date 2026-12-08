-- Prove2me | Definitions.hex_db.hex_06.Def_TCS500_Check_7473
-- name    : TCS500_Check_7473
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:40.969706+00:00
-- url     : https://prove2.me/theorems/db064bd4-190c-5a56-bb34-ccc4e8666f0b
-- title:
--   TCS-7473 · Optimal competitive ratio of online bin packing
-- statement:
--   Determine $R_{\mathrm{BP}}$, the infimum asymptotic competitive ratio of deterministic online bin packing.
--
--   ### Definitions and conventions
--
--   An input $\sigma$ is a finite sequence of real item sizes in $(0,1]$, arriving one by one. The policy knows only the revealed prefix and its own assignments. It must assign each item irrevocably to a unit-capacity bin on arrival. It cannot split items or move them later. The sequence length is unknown, and computation is unrestricted.
--
--   Let $A(\sigma)$ be the number of nonempty bins used by a deterministic policy and $\operatorname{OPT}(\sigma)$ the minimum for an offline packing. Both are zero on the empty sequence. Use the [asymptotic competitive ratio](https://vaclavrozhon.github.io/atlas/definitions.html#online): $R_{\mathrm{BP}}$ is the infimum of $r\ge1$ for which a single policy $A$ and a constant $b\ge0$ satisfy $A(\sigma)\le r\operatorname{OPT}(\sigma)+b$ on every sequence. The same $b$ applies to every input length and choice of sizes.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Online cost and competitive ratio](https://vaclavrozhon.github.io/atlas/definitions.html#online), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply a real number a and a complete Lean-checked proof that its absolute distance from the defined optimal ratio is at most 1/100. Certified upper and lower bounds with gap at most 1/50 qualify via their midpoint. To certify an upper endpoint $U$, for each $\eta>0$ it suffices to give one policy and one additive constant working at ratio $U+\eta$ on every input. To certify a lower endpoint $L$, for every $1\le r<L$, every eligible policy and every additive constant $b\ge0$, prove that some input violates the bound with $r,b$.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `a : ℝ`. Import `Definitions.Def_TCS500_Check_7473` and use `TCS500_Check_7473 a` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-7473, Optimal competitive ratio of online bin packing. https://vaclavrozhon.github.io/atlas/index.html#TCS-7473
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Online.lean
--   Reference: A new lower bound for classic online bin packing The lower-bound construction uses rational item sizes. Theorem 9 gives the limiting value (1363 − √1387369)/120, approximately 1.542780906473. https://arxiv.org/abs/1807.05554

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

def TCS500_Check_7473 (a : ℝ) : Prop :=
  Atlas500.GroupC.TCS7473 a


