-- Prove2me | Definitions.hex_d4.hex_2b.Def_PerfCompQPS_QAMQCMA
-- name    : PerfCompQPS_QAMQCMA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:03.812087+00:00
-- url     : https://prove2.me/theorems/d42b5253-3437-5eb4-8f1d-3dfcee4ca5ff
-- title:
--   QAM_G(c, s) with classical public coins and QCMA_G(c, s) with classical witnesses
-- statement:
--   - $\mathrm{QAM}_G(c,s)$ (following [MW05, KLN19]): there are a polynomially bounded coin length $r$ ($1^{r(|x|)}$ computable in polynomial time from $x$) and a polynomial-time machine mapping the code of $(x,y)$, $y\in\{0,1\}^{r(|x|)}$, to the code of a verifier $V_{x,y}$ over $G$ (published `Verifier`, acceptance operator $M_{x,y}$) such that on yes inputs some choice of proof states $\rho_y$ has $2^{-r}\sum_y\operatorname{Tr}(M_{x,y}\rho_y)\ge c$, and on no inputs every choice has $2^{-r}\sum_y\operatorname{Tr}(M_{x,y}\rho_y)\le s$ (the verifier sends uniformly random $y$; the prover, seeing $y$, answers with a quantum proof).
--   - $\mathrm{QCMA}_G(c,s)$: as $\mathrm{QMA}_G(c,s)$ with computational-basis proofs $|z\rangle\langle z|$ only: on yes inputs some $z$ has $\langle z|M|z\rangle\ge c$, on no inputs every $z$ has $\langle z|M|z\rangle\le s$ (equivalently $\Lambda(M)\preceq sI$).
--
--   **Formalization Note** The pair $(x,y)$ is coded as each bit of $x$ preceded by $1$, then $0$, then $y$. The paper defines QAM only in words (p. 2); this is the standard [MW05] definition.
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Section 1, p. 2 (QAM); Section 1.4, p. 7 (QCMA, Λ(M))

import Definitions.hex_f9.hex_f4.Def_PerfCompQPS_Gates

open Matrix

/-!
# The classes `QAM_G(c, s)` and `QCMA_G(c, s)`

Liu and Vidick, arXiv:2609.15926v3, §1 (p. 2: QAM, "the verifier sending classical public coins")
and §1.4 (p. 7: QCMA, classical witnesses, the effective operator `Λ(M) = ∑_z ⟨z|M|z⟩ |z⟩⟨z|`).
Both are built on the published `QMAPerfectCompleteness.Main.Verifier` (a circuit over `G` on a proof
register and ancillas, its acceptance operator `E = M`, the acceptance probability `Tr(Mρ)`).

QAM follows [MW05, KLN19]: on input `x` the verifier draws `y ∈ {0,1}^{r(|x|)}` uniformly at random
and sends it; the prover, seeing `y`, answers with a quantum proof; the verifier runs `V_{x,y}`.
-/

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable PromiseProblem)

/-- A decodable code of the pair `(x, y)`: each bit of `x` preceded by `1`, then `0`, then `y`. -/
def pairEnc (x y : Str) : Str := (x.flatMap fun b => [true, b]) ++ [false] ++ y

/-- `QAM_G(c, s)`: there are a coin length `r` (with `1^{r(|x|)}` computable in polynomial time from
`x`, so `r` is polynomially bounded) and a polynomial-time machine mapping the code of `(x, y)`,
`|y| = r(|x|)`, to the code of a verifier `V_{x,y}` over `G`, such that on yes inputs some choice of
proofs `ρ_y` (one for each coin string `y`) has average acceptance `2^{-r} ∑_y Tr(M_{x,y} ρ_y) ≥ c`,
and on no inputs every choice of proofs has average acceptance at most `s`. -/
def QAMClass (G : GateSet) (c s : ℝ) : Set PromiseProblem :=
  {L | ∃ (r : ℕ → ℕ) (gen : Str → Str) (V : Str → Str → Verifier G),
    PolyTimeComputable (fun x => List.replicate (r x.length) true) ∧
    PolyTimeComputable gen ∧
    (∀ x y, y.length = r x.length → gen (pairEnc x y) = (V x y).encode) ∧
    (∀ x ∈ L.yes, ∃ ρ : (y : Fin (r x.length) → Bool) →
        Matrix (V x (List.ofFn y)).Proof (V x (List.ofFn y)).Proof ℂ,
      (∀ y, (V x (List.ofFn y)).IsProofState (ρ y)) ∧
      c ≤ (2 ^ r x.length : ℝ)⁻¹ * ∑ y, (V x (List.ofFn y)).acceptProb (ρ y)) ∧
    (∀ x ∈ L.no, ∀ ρ : (y : Fin (r x.length) → Bool) →
        Matrix (V x (List.ofFn y)).Proof (V x (List.ofFn y)).Proof ℂ,
      (∀ y, (V x (List.ofFn y)).IsProofState (ρ y)) →
      (2 ^ r x.length : ℝ)⁻¹ * ∑ y, (V x (List.ofFn y)).acceptProb (ρ y) ≤ s)}

/-- The computational basis state `|z⟩⟨z|` of the proof register. -/
def basisState {ι : Type} [DecidableEq ι] (z : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = z ∧ j = z then 1 else 0

/-- `QCMA_G(c, s)`: as `QMAClass G c s` with classical (computational-basis) proofs only: on yes
inputs some basis proof `z` is accepted with probability `⟨z|M|z⟩ ≥ c`, on no inputs every basis
proof has `⟨z|M|z⟩ ≤ s` (equivalently `Λ(M) ⪯ sI`). -/
def QCMAClass (G : GateSet) (c s : ℝ) : Set PromiseProblem :=
  {L | ∃ (gen : Str → Str) (V : Str → Verifier G),
    PolyTimeComputable gen ∧ (∀ x, gen x = (V x).encode) ∧
    (∀ x ∈ L.yes, ∃ z, c ≤ (V x).acceptProb (basisState z)) ∧
    (∀ x ∈ L.no, ∀ z, (V x).acceptProb (basisState z) ≤ s)}

end PerfCompQPS


