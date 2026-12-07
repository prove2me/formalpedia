-- Prove2me | Definitions.hex_81.hex_b7.Def_OptDQI_PEEA
-- name    : OptDQI_PEEA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:13.268+00:00
-- url     : https://prove2.me/theorems/81b7033b-09f1-5fe0-989f-82fca8501ea8
-- title:
--   Polynomial EEA remainder sequence and the synchronized PEEA cycle model
-- statement:
--   Let $A,B$ be polynomials over a finite field $\mathbb F_q$ with $n=\deg A$ and $\deg B<n$, using $\deg 0=-1$. Put $R_{-1}=A$ and $R_0=B$; iteration $i\ge1$ divides $R_{i-2}$ by $R_{i-1}$,
--
--   $$
--   R_{i-2}=Q_iR_{i-1}+R_i,\qquad \deg R_i<\deg R_{i-1}.
--   $$
--
--   Write $d_i=\deg Q_i$ for $i\ge1$, $d_0=1$, $s_i=\deg R_{i-1}-\deg R_i$, $D_k=\sum_{i=1}^kd_i$ and $S_k=\sum_{i=1}^ks_i$ (Definition D.1). The **Full PEEA** runs until the first $R_k=0$; the **Half-PEEA** halts after the first iteration $k$ with $\deg R_k<\lfloor n/2\rfloor$ (no iteration if $\deg B<\lfloor n/2\rfloor$).
--
--   **Cycle model.** Iteration $i$ of the optimized synchronized implementation has four stages: Stage 1 (long division) takes as many cycles as $Q_i$ has coefficients; Stage 2 (remainder normalization) takes $s_i$ cycles; Stage 3 (cofactor alignment) takes $d_{i-1}$ cycles (one cycle in iteration 1, hence $d_0=1$); Stage 4 (cofactor update) takes as many cycles as $Q_i$ has coefficients, the register swap being free. The total for $k$ iterations is $T=\sum_{i=1}^kT_i$. In the Half-PEEA, Stage 2 of the last iteration stops once the remainder register has length $\lfloor n/2\rfloor$ and takes $\deg R_{k-1}-\lfloor n/2\rfloor+1$ cycles.
--
--   These definitions state Lemmas D.2–D.4 and Theorems D.5, D.6.
--
--   **Formalization Note** `degZ` is the degree in $\mathbb Z$ with `degZ 0 = -1`; `peeaSeq A B j` is $R_{j-1}$ and uses Mathlib's polynomial `%` and `/`. The number of iterations is given by the predicates `IsFullRun A B k` ($R_0,\dots,R_{k-1}\ne0$, $R_k=0$) and `IsHalfRun A B k`, each of which determines $k$ uniquely. Stage durations are defined separately; the per-iteration formula of Lemma D.3 is not built in.
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, pp. 49-50, Appendix D, Definition D.1, proof of Lemma D.3 and Section D 2

import Mathlib

namespace OptDQI

open Polynomial

variable {F : Type*} [Field F]

open scoped Classical in
/-- Degree with the convention $\deg 0 = -1$ (Appendix D, p. 49). -/
noncomputable def degZ (p : F[X]) : ℤ := if p = 0 then -1 else (p.natDegree : ℤ)

/-- The PEEA remainder sequence, shifted by one: `peeaSeq A B j` is $R_{j-1}$. So $R_{-1} = A$, $R_0 = B$, and
iteration $i \ge 1$ divides $R_{i-2}$ by $R_{i-1}$ with remainder $R_i = R_{i-2} \bmod R_{i-1}$
(Appendix D, p. 49). -/
noncomputable def peeaSeq (A B : F[X]) : ℕ → F[X]
  | 0 => A
  | 1 => B
  | (j + 2) => peeaSeq A B j % peeaSeq A B (j + 1)

/-- The quotient $Q_i = R_{i-2} \,\mathrm{div}\, R_{i-1}$ computed in iteration $i \ge 1$
(so $R_{i-2} = Q_i R_{i-1} + R_i$); the value at $i = 0$ is an unused placeholder. -/
noncomputable def peeaQuot (A B : F[X]) : ℕ → F[X]
  | 0 => 0
  | (i + 1) => peeaSeq A B i / peeaSeq A B (i + 1)

/-- $d_i = \deg Q_i$ for $i \ge 1$, and $d_0 := 1$ (Definition D.1). -/
noncomputable def quotDeg (A B : F[X]) : ℕ → ℤ
  | 0 => 1
  | (i + 1) => degZ (peeaQuot A B (i + 1))

/-- $s_i = \deg R_{i-1} - \deg R_i$ for $i \ge 1$, the degree reduction of the remainder (Definition D.1);
the value at $i = 0$ is an unused placeholder. -/
noncomputable def degRed (A B : F[X]) : ℕ → ℤ
  | 0 => 0
  | (i + 1) => degZ (peeaSeq A B (i + 1)) - degZ (peeaSeq A B (i + 2))

/-- $D_k = \sum_{i=1}^k d_i$. -/
noncomputable def Dsum (A B : F[X]) (k : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 k, quotDeg A B i

/-- $S_k = \sum_{i=1}^k s_i$. -/
noncomputable def Ssum (A B : F[X]) (k : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 k, degRed A B i

/-- `IsFullRun A B k`: the Full PEEA on inputs $(A, B)$ performs exactly $k$ iterations, i.e. it runs until
the first remainder that vanishes: $R_0, \dots, R_{k-1} \ne 0$ and $R_k = 0$ ($k = 0$ iff $B = 0$). -/
def IsFullRun (A B : F[X]) (k : ℕ) : Prop :=
  peeaSeq A B (k + 1) = 0 ∧ ∀ i < k, peeaSeq A B (i + 1) ≠ 0

/-- `IsHalfRun A B k`: the Half-PEEA on inputs $(A, B)$, $n = \deg A$, performs exactly $k$ iterations: it
halts after the first iteration $k$ with $\deg R_k < \lfloor n/2 \rfloor$ ($k = 0$ iff
$\deg B < \lfloor n/2\rfloor$), Section D 2, p. 50. -/
def IsHalfRun (A B : F[X]) (k : ℕ) : Prop :=
  degZ (peeaSeq A B (k + 1)) < ((A.natDegree / 2 : ℕ) : ℤ) ∧
    ∀ i < k, ((A.natDegree / 2 : ℕ) : ℤ) ≤ degZ (peeaSeq A B (i + 1))

/-- Stage 1 of iteration $i$ (polynomial long division): as many cycles as $Q_i$ has coefficients. -/
noncomputable def stage1 (A B : F[X]) (i : ℕ) : ℤ := ((peeaQuot A B i).natDegree : ℤ) + 1

/-- Stage 2 of iteration $i$ (remainder normalization): as many cycles as the degree reduction $s_i$. -/
noncomputable def stage2 (A B : F[X]) (i : ℕ) : ℤ := degRed A B i

/-- Stage 3 of iteration $i \ge 1$ (Bézout cofactor alignment): the degree growth $d_{i-1}$ from the prior
iteration; in iteration 1 this is the one cycle aligning $U_{-1} = 0$, $U_0 = 1$ ($d_0 = 1$). -/
noncomputable def stage3 (A B : F[X]) : ℕ → ℤ
  | 0 => 0
  | (i + 1) => quotDeg A B i

/-- Stage 4 of iteration $i$ (Bézout cofactor update): as many cycles as $Q_i$ has coefficients. The register
swap (Step 5) runs during the last cycle of this stage and costs nothing extra. -/
noncomputable def stage4 (A B : F[X]) (i : ℕ) : ℤ := ((peeaQuot A B i).natDegree : ℤ) + 1

/-- Cycles of iteration $i$ of the optimized synchronized PEEA: the sum of its four stage durations. -/
noncomputable def iterCycles (A B : F[X]) (i : ℕ) : ℤ :=
  stage1 A B i + stage2 A B i + stage3 A B i + stage4 A B i

/-- Total cycles $T = \sum_{i=1}^k T_i$ of $k$ iterations of the synchronized PEEA (Full PEEA). -/
noncomputable def fullCycles (A B : F[X]) (k : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 k, iterCycles A B i

/-- Stage 2 of iteration $i$ of a Half-PEEA run of $k$ iterations: as in the Full PEEA, except in the last
iteration $i = k$, where remainder normalization stops once the remainder register has length
$\lfloor n/2\rfloor$ and takes $\deg R_{k-1} - \lfloor n/2 \rfloor + 1$ cycles ($n = \deg A$; p. 50). -/
noncomputable def halfStage2 (A B : F[X]) (k i : ℕ) : ℤ :=
  if i = k then degZ (peeaSeq A B k) - ((A.natDegree / 2 : ℕ) : ℤ) + 1 else degRed A B i

/-- Total cycles of a Half-PEEA run of $k$ iterations. -/
noncomputable def halfCycles (A B : F[X]) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, (stage1 A B i + halfStage2 A B k i + stage3 A B i + stage4 A B i)

end OptDQI


