-- Prove2me | Definitions.hex_5f.hex_bb.Def_AirrW2BartheNaor43
-- name    : AirrW2BartheNaor43
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:43:11.4097+00:00
-- url     : https://prove2.me/theorems/5fbbd12b-c19f-5d84-af11-fd14c0ed7f4d
-- title:
--   Barthe–Naor Projection Branches $B_{\mathrm{diag}}(q), L(q)$, Log-Ratio $h(\theta)$, and Fourier Projection Volume $V_q(a)$
-- statement:
--   Mathlib definitions of the Szarek diagonal branch $2^{1/2 - 1/q}$, the Gaussian main-diagonal limit $\sqrt{2(1-1/q)/\sin(\pi(1-1/q))}$, the log-ratio $h(\theta)$, the convergent characteristic series $\phi(\theta, u)$, and the Barthe–Naor Fourier integral representation of $V_q(a)$.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-1WNJQATQEY9Y384V`](https://airr.science/papers/ARR-2026-1WNJQATQEY9Y384V/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-1WNJQATQEY9Y384V, https://airr.science/papers/ARR-2026-1WNJQATQEY9Y384V/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-1WNJQATQEY9Y384V)
  Exact Dimension-Free Threshold q_0 = 4/3 for Minimal Hyperplane Projections of B_q^n (1 <= q <= 2)
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace AirrW2BartheNaor43

open Real Finset MeasureTheory

/-- Szarek diagonal branch `B_diag(q) = 2^(1/2 - 1/q)` (`1 <= q <= 2`). -/
noncomputable def diagBranch (q : ℝ) : ℝ :=
  (2 : ℝ) ^ ((1 / 2 : ℝ) - 1 / q)

/-- Gaussian asymptotic main-diagonal branch `L(q) = √(2(1 - 1/q) / sin(π(1 - 1/q)))`. -/
noncomputable def gaussBranch (q : ℝ) : ℝ :=
  Real.sqrt (2 * (1 - 1 / q) / Real.sin (Real.pi * (1 - 1 / q)))

/-- Barthe–Naor log-ratio function `h(θ) = log(2θ / sin(πθ)) - (2θ - 1) log 2` for `θ = 1 - 1/q`. -/
noncomputable def hLogRatio (θ : ℝ) : ℝ :=
  Real.log (2 * θ / Real.sin (Real.pi * θ)) - (2 * θ - 1) * Real.log 2

/-- Characteristic function `φ(θ, u)` of the Barthe–Naor 1D random variable `Z_q` (`θ = 1 - 1/q`),
    given by its globally convergent power series (Lemma `phi_props` of ARR-2026-1WNJQATQEY9Y384V). -/
noncomputable def phiChar (θ u : ℝ) : ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ k) * (Real.Gamma (1 + (2 * (k : ℝ) - 1) * θ) /
    ((Nat.factorial (2 * k) : ℝ) * Real.Gamma (1 - θ))) * u ^ (2 * k)

/-- Barthe–Naor Fourier integral representation of the normalized hyperplane projection volume
    `V_q(a) = vol_{n-1}(P_{a^⊥} B_q^n) / vol_{n-1}(B_q^{n-1})` for `q ∈ (1, 2]` (`θ = 1 - 1/q`). -/
noncomputable def projVol {n : ℕ} (q : ℝ) (a : Fin n → ℝ) : ℝ :=
  let θ := 1 - 1 / q
  (2 / Real.pi) * Real.Gamma (1 - θ) *
    ∫ t in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin n, phiChar θ (a i * t)) / (t ^ 2)

end AirrW2BartheNaor43


