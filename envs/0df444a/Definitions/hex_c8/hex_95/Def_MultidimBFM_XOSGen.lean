-- Prove2me | Definitions.hex_c8.hex_95.Def_MultidimBFM_XOSGen
-- name    : MultidimBFM_XOSGen
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:32.356008+00:00
-- url     : https://prove2.me/theorems/c8958bd3-629b-5e66-9f05-1f6eb42653e4
-- title:
--   Algorithm XOS-Gen
-- statement:
--   Algorithm XOS-Gen with parameters $\lambda,p$ (p. 26, PDF 27), on the random outcome (split $\omega$, coin $b$, $\Pr[b]=p$):
--   1. $V_1=V_1^*=\max\{v(S):S\subseteq U_1,\ c(S)\le B\}$.
--   2. If $b$: output $S^*\in\arg\max\{v(S)-\frac{\lambda V_1}{B}c(S):S\subseteq U_2,\ v(S)\le\lambda V_1\}$ (a constrained-demand answer given by a selection rule), and $\emptyset$ when $V_1=0$.
--   3. If not $b$: output Mechanism 2ndOpt's set (its selection rule).
--
--   **Formalization Note** At $V_1=0$ the price $\kappa=\lambda V_1/B$ is $0$ and the VCG payments $(1/\kappa)(\dots)$ are undefined; the step then outputs $\emptyset$ (boundary repair; the value analysis is unaffected). Payments are not part of the definition: the theorems quantify existentially over them ("together with suitable payments").
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §5.2, Algorithm XOS-Gen, p. 26, PDF 27

import Mathlib
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition
import Definitions.hex_a2.hex_fb.Def_MultidimBFM_SecondOpt

namespace MultidimBFM

/-!
# Algorithm XOS-Gen

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3, §5.2, Algorithm XOS-Gen (p. 26, PDF 27).

**Formalization Note.**
* Random outcomes are pairs `(ω, b)`: the split `ω` (step 1) and the coin `b` (step 4, `true` with
  probability `p`): `coinProb p`.
* Step 2: `V₁ = V*₁ = max {v(S) : S ⊆ U₁, c(S) ≤ B}` (`xosGenV1`).
* Step 3: `S* ∈ argmax {v(S) − (λV₁/B) c(S) : S ⊆ U₂, v(S) ≤ λV₁}`, given by a selection rule
  `sel ω c` (any constrained-demand answer; ties open).
* **Boundary repair.** When `V₁ = 0` the price `κ = λV₁/B` is `0` and the paper's VCG payments
  `(1/κ)(…)` are undefined; with `κ = 0` the step ignores costs and no payments make it budget
  feasible in general. Here step 3 outputs `∅` (with zero payments) when `V₁ = 0`. The value
  analysis is unaffected: it only uses `v(S*) ≥ λV₁/2 − opt^(2)`, which holds trivially for
  `S* = ∅` when `V₁ = 0`.
* Step 4's 2ndOpt branch is `secondOpt` with its selection rule `sel2` (allocation only; payments
  are existentially quantified in the theorems, as "together with suitable payments").
-/

open Finset

/-- Step 2 of XOS-Gen: `V₁ = V*₁`. -/
noncomputable def xosGenV1 {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (ω : Split k) : ℝ :=
  vStar owner v B c (U1 owner ω)

/-- Step 3 selection rule specification for XOS-Gen with parameter `λ`: whenever `V₁ > 0`,
`sel ω c ∈ argmax {v(S) − (λV₁/B) c(S) : S ⊆ U₂, v(S) ≤ λV₁}`. -/
def IsXOSGenSel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B lam : ℝ) (sel : Split k → Profile n k → Finset (Fin n)) : Prop :=
  ∀ ω c, InClass C c → 0 < xosGenV1 owner v B c ω →
    IsCDemandMax owner v c (U2 owner ω) (lam * xosGenV1 owner v B c ω / B)
      (lam * xosGenV1 owner v B c ω) (sel ω c)

/-- The allocation of Algorithm XOS-Gen on the random outcome `(ω, b)`. -/
noncomputable def xosGenAlloc {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (B : ℝ) (sel : Split k → Profile n k → Finset (Fin n))
    (sel2 : Profile n k → Fin k × Finset (Fin n)) : Split k × Bool → Profile n k → Finset (Fin n) :=
  fun x c =>
    if x.2 then (if 0 < xosGenV1 owner v B c x.1 then sel x.1 c else ∅) else (sel2 c).2

end MultidimBFM


