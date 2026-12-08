-- Prove2me | Definitions.hex_c6.hex_51.Def_TCS500_Check_0441
-- name    : TCS500_Check_0441
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:15.552064+00:00
-- url     : https://prove2.me/theorems/c651a66b-72cf-5946-a616-4f82bb44d3fb
-- title:
--   TCS-0441 · Characterizing CSP languages with linear non-redundancy
-- statement:
--   Characterize all finite constraint languages $\Gamma$ over arbitrary finite nonempty domains for which every $n$-variable formula has a subformula with at most $C_\Gamma n$ constraints and exactly the same set of satisfying assignments, for some constant $C_\Gamma$ independent of the formula and $n$. Equivalently, determine the class-membership function $\chi_{\mathrm{lin}}$ on all such finite languages, taking value $1$ when this property holds and $0$ otherwise. The target is the full classification from Question 8; it is not restricted to Boolean domains or to a proposed sufficient condition.
--
--   ### Definitions and conventions
--
--   A language $\Gamma$ consists of a finite nonempty domain $D=\{1,\ldots,d\}$ and a finite list of named relations $R\subseteq D^{r}$, each with a positive integer arity $r$. Empty and full relations, and the empty list of relations, are permitted. The domain, arities and relation tables give the entire description. A formula $F$ on variables $V=\{1,\ldots,n\}$, $n\geq1$, is a finite conjunction of constraints $R(x_1,\ldots,x_{r})$ from this language. Variable repetitions and repeated constraints are permitted. An assignment $a:V\to D$ satisfies the constraint when $(a(x_1),\ldots,a(x_{r}))\in R$, and satisfies $F$ when it satisfies every constraint. Write $\operatorname{Sol}_{D}(F)\subseteq D^{V}$ for this set; it may be empty.
--
--   A subformula $F'\subseteq F$ is obtained only by deleting constraint occurrences, keeping the same variables and domain. It may have isolated variables and no constraints. The preservation requirement is $\operatorname{Sol}_{D}(F')=\operatorname{Sol}_{D}(F)$, as sets of assignments on the original $V$. It is stronger than merely preserving whether a satisfying assignment exists. No new constraints, new variables, weights or relaxation of relations are allowed.
--
--   Define
--
--   $$
--   \operatorname{nr}_\Gamma(n)=\max_{F}\ \min_{\substack{F'\subseteq F\\\operatorname{Sol}_{D}(F')=\operatorname{Sol}_{D}(F)}} |F'|,
--   $$
--
--   where $F$ ranges over all formulas on these $n$ variables and $|F'|$ counts constraint occurrences. This maximum is finite: duplicate occurrences do not change solutions, and there are at most $\sum_{R\in\Gamma}n^{\operatorname{arity}(R)}$ distinct constraints. An equivalent definition is the maximum size of a formula in which every constraint is non-redundant. A constraint $C$ is non-redundant when there is an assignment satisfying all other constraints but violating $C$. Unsatisfiable formulas are included; no satisfiability promise is made.
--
--   The numerical function being classified is
--
--   $$
--   \chi_{\mathrm{lin}}(\Gamma)=\begin{cases}1,&\exists C\in\mathbb N_{\geq1}\ \forall n\geq1:\ \operatorname{nr}_\Gamma(n)\leq Cn,\\0,&\text{otherwise.}\end{cases}
--   $$
--
--   Its domain consists of every finite language just defined, with no global bound on domain size, arity or number of relations. The hidden constant may depend on the whole fixed language. Requiring the bound at all positive $n$ is equivalent to asymptotic $O(n)$, since finitely many exceptions can be absorbed in the constant. A bound of $n\log n$ or $n^{1+o(1)}$ does not meet it.
--
--   This is a mathematical classification of an extremal property. No polynomial-time procedure for finding $F'$, recognizing languages, or deciding satisfiability is built into the target. A structural criterion or another substantive unambiguous mathematical description of the membership function can specify an answer without a predetermined syntactic form. Introducing the characteristic function records the same classification target, rather than replacing it with an optimal-growth problem for $\operatorname{nr}_\Gamma$.
--
--   Shared definitions for this card include [Finite relational structures and conjunctive queries](https://vaclavrozhon.github.io/atlas/definitions.html#relational), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply a real-valued function $g$ on the stated full domain and a complete mathematically correct proof checked in Lean that $|g(\Gamma)-\chi_{\mathrm{lin}}(\Gamma)|\leq1/100$ for every finite language $\Gamma$. An exact necessary-and-sufficient characterization of class membership also qualifies. The supplied description must determine membership substantively; merely renaming the defining optimization or repeating that a language is linear exactly when it has linear non-redundancy is not an answer. No efficient recognition algorithm is required. Prove both membership and nonmembership sides of the characterization, including all domains and arities. A sufficient algebraic condition, a finite table of small languages, a near-linear bound or a decision-preserving kernel alone does not settle the full target.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `classify : (σ : TCS500.Full.D.Sig) → (d : ℕ) → TCS500.Full.D.Rel σ (Fin d) → ℝ`. Import `Definitions.Def_TCS500_Check_0441` and use `TCS500_Check_0441 classify` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-0441, Characterizing CSP languages with linear non-redundancy. https://vaclavrozhon.github.io/atlas/index.html#TCS-0441
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Relational.lean
--   Reference: PACS 2024: Workshop on Parameterized Algorithms and Constraint Satisfaction — Open problems Version dated 7 July 2024; §6, Question 8, pp. 4–5: all languages with O(n) non-redundancy, preserving the full solution set. https://pacs2024.github.io/pacs2024-open-problems.pdf

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

def TCS500_Check_0441 (classify : (σ : TCS500.Full.D.Sig) → (d : ℕ) → TCS500.Full.D.Rel σ (Fin d) → ℝ) : Prop :=
  TCS500.Full.D.linearConstraints classify


