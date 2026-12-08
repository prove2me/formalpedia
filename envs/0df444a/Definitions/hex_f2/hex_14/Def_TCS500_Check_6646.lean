-- Prove2me | Definitions.hex_f2.hex_14.Def_TCS500_Check_6646
-- name    : TCS500_Check_6646
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:54.66342+00:00
-- url     : https://prove2.me/theorems/f214ef54-55a1-51dc-bab8-16dec90abe31
-- title:
--   TCS-6646 · Martin’s conjecture
-- statement:
--   Assume $\mathsf{ZF}+\mathsf{DC}+\mathsf{AD}$. Is the following conjunction true for all total Turing-invariant functions $f:2^{\omega}\to2^{\omega}$? Part I: every such $f$ is constant in Turing degree on a cone or computes its input on a cone. Part II: the relation $\leq_M$ of Turing reducibility on a cone prewellorders the set $\mathcal F$ of all such functions above the identity on a cone, and for every $f\in\mathcal F$, its pointwise Turing jump $f'$ has rank exactly $\operatorname{rank}_M(f)+1$ in that same prewellorder. All functions, cones, ordinals and quantifiers are interpreted within the stated set-theoretic universe.
--
--   ### Definitions and conventions
--
--   Write $\omega=\{0,1,2,\ldots\}$ and $2^{\omega}=\{x:\omega\to\{0,1\}\}$. Such a real is identified with the subset $\{n:x(n)=1\}$ of $\omega$. Fix an acceptable effective enumeration $(\Phi_e)_{e\in\omega}$ of ordinary oracle Turing programs with natural-number inputs and outputs. The oracle answers membership queries in a real. Define $x\leq_T y$ to mean that some index $e$ satisfies $\Phi_e^y(n)\downarrow=x(n)$ for every $n\in\omega$, with no time bound. The single index computes the entire real, and may depend on $x,y$. Define $x\equiv_T y$ by mutual reducibility. A Turing degree is an equivalence class for $\equiv_T$. The jump $y'$ is the characteristic real of $\{e:\Phi_e^y(e)\text{ halts}\}$. Any acceptable effective numbering gives the same induced operation on degrees.
--
--   A total function $f:2^{\omega}\to2^{\omega}$ is Turing-invariant when $\forall x,y:\ x\equiv_T y\Rightarrow f(x)\equiv_T f(y)$. No computability, measurability, Borel definability, order preservation or uniform production of reduction indices is required. The quantifiers concern functions on reals with this invariance property; no choice of a representative from every Turing degree is assumed.
--
--   For $a\in2^{\omega}$, the cone with base $a$ is $C_a=\{x\in2^{\omega}:a\leq_T x\}$. Being constant in degree on a cone means
--
--   $$
--   \exists a,b\in2^{\omega}\;\forall x\in C_a:\ f(x)\equiv_T b.
--   $$
--
--   Being above the identity on a cone means
--
--   $$
--   \exists a\in2^{\omega}\;\forall x\in C_a:\ x\leq_T f(x).
--   $$
--
--   The base may depend on $f$. Constancy is equality of degrees, not literal equality of output reals. A cone requirement holds for every real in that cone, not merely infinitely many reals or a set of full ordinary Lebesgue measure.
--
--   For invariant $f,g$, define
--
--   $$
--   f\leq_M g\quad\Longleftrightarrow\quad\exists a\in2^{\omega}\;\forall x\in C_a:\ f(x)\leq_T g(x).
--   $$
--
--   The base may depend on both functions; no single base must work for all comparisons. Set $f\equiv_M g$ when both $f\leq_M g$ and $g\leq_M f$. Let $\mathrm{id}(x)=x$ and $\mathcal F=\{f:2^{\omega}\to2^{\omega}: f\text{ is Turing-invariant and }\mathrm{id}\leq_M f\}$. The prewellorder clause means that $\leq_M$ is reflexive, transitive and total on $\mathcal F$, and that the induced order on the set $\mathcal F/{\equiv_M}$ is a well-order: every nonempty subset of that quotient has a least member. Its strict order is $[g]<[f]$ when $g\leq_M f$ and $f\not\leq_M g$. When this clause holds, $\operatorname{rank}_M(f)$ is the ordinal order type of the quotient classes strictly below $[f]$, with its least class having rank zero. The pointwise jump is $f'(x)=(f(x))'$. The $+1$ in Part II is ordinal successor, and the rank is computed in the full quotient above the identity, not a selected definable subclass.
--
--   The background $\mathsf{ZF}$ is Zermelo–Fraenkel set theory without the axiom of choice. Full dependent choice $\mathsf{DC}$ asserts that for every nonempty set $S$, every relation $R\subseteq S\times S$ with $\forall s\in S\;\exists t\in S:\ sRt$, and every $s_0\in S$, there is a sequence $(s_n)_{n\in\omega}$ starting at $s_0$ with $s_nRs_{n+1}$ for all $n$. The axiom of determinacy $\mathsf{AD}$ asserts that for every set $W\subseteq\omega^{\omega}$, the following perfect-information game is determined. Players I and II alternate choosing natural numbers, with I moving at even-numbered stages starting at zero; I wins exactly when the resulting sequence belongs to $W$. A strategy assigns a next move to every finite history at that player’s turn, and is winning if every infinite play compatible with it is won by that player. Determined means that one player has such a winning strategy. No regularity condition is imposed on $W$. These are internal set-theoretic axioms; the full axiom of choice is not added to them.
--
--   In a model-theoretic formulation, either answer must hold in every model of the stated background. Internal arithmetic on $\omega$ can be presented by its set-coded addition and multiplication graphs, which ZF determines by recursion. For Part II an equivalent certificate is an internal function from $\mathcal F$ onto an ordinal. It must take equal values exactly on equivalent functions, preserve and reflect the order of their classes, and send each jump to the successor of the original value.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics).
--
--   ### Answer criterion
--
--   Give a complete, mathematically correct proof checked in Lean of both parts of the conjunction under $\mathsf{ZF}+\mathsf{DC}+\mathsf{AD}$, or a refutation of at least one part under that same background. A refutation of Part I must establish the existence of an invariant function that is neither constant in degree on any cone nor above the identity on any cone. A refutation of Part II must establish failure of the stated full prewellorder or, when that prewellorder exists, failure of the exact jump-successor clause. A result only for uniformly invariant, Borel, regressive or order-preserving functions does not prove the full conjunction. Counterexamples obtained with the full axiom of choice do not refute the stated determinacy version. The Lean formalization must represent the set-theoretic background faithfully, for example through an internal set universe and its satisfaction relation, with all reals and functions interpreted there; importing ambient choice into that universe and deriving a contradiction with determinacy is not a proof of this target. No unproved classification or uniformity principle may be substituted for a required part.
--
--   ### Using the answer checker
--
--   Supply one Boolean value for the resolution under the stated set-theoretic background. The Lean argument is `answer : Bool`. Import `Definitions.Def_TCS500_Check_6646` and use `TCS500_Check_6646 answer` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-6646, Martin’s conjecture. https://vaclavrozhon.github.io/atlas/index.html#TCS-6646
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Determinacy.lean
--   Reference: On the Hierarchy of Natural Theories Bulletin of Symbolic Logic 32(1), March 2026, pp. 47–81; first online 4 December 2025, DOI 10.1017/bsl.2025.10137. Full publisher HTML §6, Conjecture 6.4, Definition 6.5, Theorems 6.6–6.7 and determinacy discussion checked; publisher PDF download failed. https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/on-the-hierarchy-of-natural-theories/FEF058E948E6E8B8A4F5F174E02AFCC9

import Definitions.hex_3e.hex_29.Def_TCS500_B_Determinacy

def TCS500_Check_6646 (answer : Bool) : Prop :=
  Atlas500.B.Determinacy.tcs6646 answer


