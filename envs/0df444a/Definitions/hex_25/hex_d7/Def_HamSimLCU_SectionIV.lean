-- Prove2me | Definitions.hex_25.hex_d7.Def_HamSimLCU_SectionIV
-- name    : HamSimLCU_SectionIV
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:10.876008+00:00
-- url     : https://prove2.me/theorems/25d747b1-3269-5f83-aab8-e11862994223
-- title:
--   The Section IV simulation procedure: runs, Born-rule path probabilities, the error of Eq. (66) and the exponential count
-- statement:
--   Parameters: coefficients $C_q$, unitaries $W_q(\lambda)$ (for the paper $S_k(\lambda/\ell_q)^{\ell_q}$), the step $\lambda=t/r$ and $r$ (pp. 11-13).
--
--   * A run is a sequence of events: a successful subtraction attempt, or a failed attempt followed by its approximate inversion. It is **complete** if it has exactly $r$ successes, ends with the $r$-th, and uses at most $5r$ attempts and inversions (Lemma 11).
--   * Each attempt runs Theorem 3's protocol for $M(\lambda)=\sum_qC_qW_q(\lambda)$ on the current normalized state $\varphi$; each inversion runs it for $\sum_q|C_q|W_q(-\lambda)$ (additions only).
--     - **Full model** (Lemma 12): success has probability $\|K_0\varphi\|^2$ ($K_0$ the all-zero block) and gives $K_0\varphi/\|K_0\varphi\|$; failure-with-inversion has probability $\|K_-\varphi\|^2\,\|K'_0E(\lambda)\varphi\|^2$ and gives $E(-\lambda)E(\lambda)\varphi$; every addition failure aborts.
--     - **No-addition-error model** (Lemma 11): success and subtraction failure have probabilities $\|K_0\varphi\|^2/Z$ and $\|K_-\varphi\|^2/Z$, $Z=\|K_0\varphi\|^2+\|K_-\varphi\|^2$; inversions are exact.
--   * The **operation of a run** (Eq. (66)) applies $M(\lambda)$ for a success and $E(-\lambda)\circ E(\lambda)$ for a failure with inversion; its **error is at most $\epsilon$** if $\|(\text{operation})\psi-U(t)\psi\|\le\epsilon$ for every unit $\psi$.
--   * $\mathrm{secIVGoodProb}$: the probability that the run is complete with error at most $\epsilon$.
--   * The exponential count: every attempt and inversion applies each $W_q=S_k(\lambda/\ell_q)^{\ell_q}$ once, i.e. $\ell_q\cdot2m5^{k-1}$ exponentials, and a run has at most $5r$ of them, so at most $5r\sum_q\ell_q|S_k|$ exponentials $e^{-iH_j\tau}$.
--
--   **Formalization Note** After a failed subtraction the state is $E(\lambda)\varphi$ of Eq. (53), as the paper says (p. 11). Theorem 3's circuit applies a multiple of $(A+B)\varphi$ instead (weights $C_q/\Sigma_+$ and $|C_q|/\Sigma_-$); the two agree only when $\Sigma_+=\Sigma_-$. The procedure follows the paper.
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Section IV (pp. 11-13): Eq. (53), Lemma 11 and its proof (Eqs. (65)-(66)), proof of Lemma 12 (Eqs. (68)-(69))

import Mathlib
import Definitions.hex_64.hex_27.Def_HamSimLCU_Circuits

/-!
# The simulation procedure of Section IV

Childs, Wiebe, arXiv:1202.5822v1, Section IV (pp. 11-13): `U(t)` is simulated by `r` successful
applications of a multi-product formula `M(λ) = ∑_q C_q W_q(λ)`, `λ = t/r`, each attempted with
Theorem 3's protocol (one subtraction step). A failed subtraction applies the error map
`E(λ)` of Eq. (53), which is approximately undone by `E(−λ)` (a linear combination with positive
weights `|C_q|`, implemented by Theorem 3's protocol with additions only). The run stops with
success after the `r`-th successful subtraction; at most `5r` subtraction attempts and
approximate inversions are allowed (Lemma 11).

The procedure is parametrized by the coefficients `C : Fin (k+1) → ℝ` and the unitaries
`W : ℝ → Fin (k+1) → Matrix ι ι ℂ` (for the paper, `W(λ)_q = S_k(λ/ℓ_q)^{ℓ_q}`).

* A run is a list of events: `succ` (a successful subtraction attempt) or `failInv` (a failed
  subtraction attempt followed by its inversion). `IsCompleteRun r path`: the path has exactly
  `r` successes, ends with the `r`-th one, and uses at most `5r` attempts and inversions.
* Probabilities follow the Born rule on the circuits `lcuProtocol C (W λ)` (attempt) and
  `lcuProtocol |C| (W (−λ))` (inversion), on the current normalized state `φ`:
  - full model (`noAddErr = false`, Lemma 12): `succ` has probability `‖K₀φ‖²` with `K₀` the
    all-zero-outcome block of the attempt circuit, and leads to `K₀φ/‖K₀φ‖`; `failInv` has
    probability `‖K₋φ‖² ‖K'₀E(λ)φ‖²` (`K₋` the subtraction-failure block, `K'₀` the success block
    of the inversion circuit) and leads to `E(−λ)E(λ)φ`; any addition failure aborts the run.
  - addition-error-free model (`noAddErr = true`, Lemma 11): the subtraction outcome probabilities
    are renormalized on the event that every addition succeeds, `‖K₀φ‖²/(‖K₀φ‖² + ‖K₋φ‖²)` and
    `‖K₋φ‖²/(‖K₀φ‖² + ‖K₋φ‖²)`, and the inversion is exact.
  The state after a failed subtraction is `E(λ)φ` of Eq. (53), as the paper states (p. 11).
* `pathMap path` is the operation the run performs, in the sense of Eq. (66): a success applies
  `M(λ)` and a failure-with-inversion applies `E(−λ) ∘ E(λ)`, in the order of the run.
  `PathErrLe path target ϵ` means `‖pathMap path ψ − target ψ‖ ≤ ϵ` for every unit `ψ`
  (the operator-norm error of Eq. (66), with the maximum over unit vectors because `E` is
  normalized).
* `secIVGoodProb` is the probability that the run is complete and its operation has error at
  most `ϵ` from `target`.
* `secIVMaxExps m k ℓ λ r = 5r ∑_q ℓ_q · |S_k(λ/ℓ_q)|`: every attempt and every inversion applies each
  `W_q = S_k(λ/ℓ_q)^{ℓ_q}` once (controlled), i.e. `ℓ_q` copies of the `2m·5^{k−1}` exponentials of
  `S_k`; a run uses at most `5r` attempts and inversions, so this is the maximum, over runs, of the
  number of exponentials `e^{−iH_jτ}` applied.
-/

namespace HamSimLCU

open Matrix

/-- An event of a run of the Section IV procedure. -/
inductive SecEvent
  | succ
  | failInv
  deriving DecidableEq

instance : Fintype SecEvent :=
  ⟨{SecEvent.succ, SecEvent.failInv}, by intro x; cases x <;> simp⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalize a vector: `v / ‖v‖`. -/
noncomputable def normalize (v : ι → ℂ) : ι → ℂ := ((vnorm v : ℂ)⁻¹) • v

/-- The all-zero ancilla outcome of Theorem 3's protocol. -/
def lcuZero {k : ℕ} (C : Fin (k + 1) → ℝ) : LcuAnc C := 0

/-- The subtraction-failure outcome of Theorem 3's protocol: addition qubits `0`, subtraction qubit
`1`. -/
def lcuSubFail {k : ℕ} (C : Fin (k + 1) → ℝ) : LcuAnc C := ((1 : Fin 2), 0)

/-- The absolute values `|C_q|`. -/
def absCoeff {k : ℕ} (C : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := fun q => |C q|

/-- The success branch of an attempt: `K₀ φ`. -/
noncomputable def attemptSucc {k : ℕ} (C : Fin (k + 1) → ℝ) (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ)
    (lam : ℝ) (φ : ι → ℂ) : ι → ℂ :=
  block (lcuProtocol C (W lam)) (lcuZero C) (lcuZero C) *ᵥ φ

/-- The subtraction-failure branch of an attempt: `K₋ φ`. -/
noncomputable def attemptSubFail {k : ℕ} (C : Fin (k + 1) → ℝ)
    (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ) (lam : ℝ) (φ : ι → ℂ) : ι → ℂ :=
  block (lcuProtocol C (W lam)) (lcuSubFail C) (lcuZero C) *ᵥ φ

/-- The success branch of the inversion circuit `lcuProtocol |C| (W (−λ))`. -/
noncomputable def inversionSucc {k : ℕ} (C : Fin (k + 1) → ℝ)
    (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ) (lam : ℝ) (φ : ι → ℂ) : ι → ℂ :=
  block (lcuProtocol (absCoeff C) (W (-lam))) (lcuZero (absCoeff C)) (lcuZero (absCoeff C)) *ᵥ φ

/-- The probability of an event from the normalized state `φ` (Born rule); `noAddErr = true`
renormalizes on the event that no addition fails. -/
noncomputable def stepProb (noAddErr : Bool) {k : ℕ} (C : Fin (k + 1) → ℝ)
    (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ) (lam : ℝ) : SecEvent → (ι → ℂ) → ℝ
  | .succ, φ =>
      if noAddErr then
        vnorm (attemptSucc C W lam φ) ^ 2 /
          (vnorm (attemptSucc C W lam φ) ^ 2 + vnorm (attemptSubFail C W lam φ) ^ 2)
      else vnorm (attemptSucc C W lam φ) ^ 2
  | .failInv, φ =>
      if noAddErr then
        vnorm (attemptSubFail C W lam φ) ^ 2 /
          (vnorm (attemptSucc C W lam φ) ^ 2 + vnorm (attemptSubFail C W lam φ) ^ 2)
      else vnorm (attemptSubFail C W lam φ) ^ 2 *
        vnorm (inversionSucc C W lam (Ek (absCoeff C) W lam φ)) ^ 2

/-- The normalized state after an event. -/
noncomputable def stepNext {k : ℕ} (C : Fin (k + 1) → ℝ) (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ)
    (lam : ℝ) : SecEvent → (ι → ℂ) → (ι → ℂ)
  | .succ, φ => normalize (attemptSucc C W lam φ)
  | .failInv, φ => Ek (absCoeff C) W (-lam) (Ek (absCoeff C) W lam φ)

/-- The probability of a sequence of events from the normalized state `φ`. -/
noncomputable def pathProb (noAddErr : Bool) {k : ℕ} (C : Fin (k + 1) → ℝ)
    (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ) (lam : ℝ) : List SecEvent → (ι → ℂ) → ℝ
  | [], _ => 1
  | e :: es, φ => stepProb noAddErr C W lam e φ * pathProb noAddErr C W lam es (stepNext C W lam e φ)

/-- The operation performed along a run, in the sense of Eq. (66): `M(λ) = ∑_q C_q W_q(λ)` for a
success, `E(−λ) ∘ E(λ)` for a failure followed by its inversion. -/
noncomputable def pathMap {k : ℕ} (C : Fin (k + 1) → ℝ) (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ)
    (lam : ℝ) : List SecEvent → (ι → ℂ) → (ι → ℂ)
  | [], v => v
  | .succ :: es, v => pathMap C W lam es (nOp C W lam *ᵥ v)
  | .failInv :: es, v => pathMap C W lam es (Ek (absCoeff C) W (-lam) (Ek (absCoeff C) W lam v))

/-- A complete run: exactly `r` successes, the last event is the `r`-th success, and at most `5r`
subtraction attempts and approximate inversions. -/
def IsCompleteRun (r : ℕ) (path : List SecEvent) : Prop :=
  path.count .succ = r ∧ (path = [] ∨ path.getLast? = some .succ) ∧
    path.length + path.count .failInv ≤ 5 * r

/-- The error of a run in the sense of Eq. (66) is at most `ϵ`: `‖pathMap path ψ − target ψ‖ ≤ ϵ`
for every unit vector `ψ`. -/
def PathErrLe {k : ℕ} (C : Fin (k + 1) → ℝ) (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ) (lam : ℝ)
    (target : Matrix ι ι ℂ) (ϵ : ℝ) (path : List SecEvent) : Prop :=
  ∀ ψ : ι → ℂ, SparseHamSim.IsUnitVec ψ → vnorm (pathMap C W lam path ψ - target *ᵥ ψ) ≤ ϵ

/-- All event sequences of length at most `N`. -/
noncomputable def runsUpTo (N : ℕ) : Finset (List SecEvent) :=
  (Finset.range (N + 1)).biUnion fun n =>
    (Finset.univ : Finset (Fin n → SecEvent)).image List.ofFn

open Classical in
/-- The probability, on the unit input `ψ`, that the run is complete (`r` successes within `5r`
attempts and inversions) and that its operation is within `ϵ` of `target`. -/
noncomputable def secIVGoodProb (noAddErr : Bool) {k : ℕ} (C : Fin (k + 1) → ℝ)
    (W : ℝ → Fin (k + 1) → Matrix ι ι ℂ) (lam : ℝ) (r : ℕ) (target : Matrix ι ι ℂ) (ϵ : ℝ)
    (ψ : ι → ℂ) : ℝ :=
  ∑ path ∈ (runsUpTo (5 * r)).filter
      (fun path => IsCompleteRun r path ∧ PathErrLe C W lam target ϵ path),
    pathProb noAddErr C W lam path ψ

/-- The maximum, over runs, of the number of exponentials `e^{−iH_jτ}` applied by the Section IV
procedure built on Suzuki's `S_k` with nodes `ℓ`: `5r` attempts and inversions, each applying every
`W_q = S_k(λ/ℓ_q)^{ℓ_q}` once. -/
noncomputable def secIVMaxExps (m k : ℕ) (ℓ : Fin (k + 1) → ℕ) (lam : ℝ) (r : ℕ) : ℕ :=
  5 * r * ∑ q, ℓ q * (SparseHamSim.suzuki m k (lam / (ℓ q : ℝ))).length

end HamSimLCU


