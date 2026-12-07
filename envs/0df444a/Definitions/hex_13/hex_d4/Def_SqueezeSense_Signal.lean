-- Prove2me | Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
-- name    : SqueezeSense_Signal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:23.872054+00:00
-- url     : https://prove2.me/theorems/13d4a4a5-2d78-5672-ac49-c168d0447309
-- title:
--   The pulsed signal, the step signal, i.i.d. blocks and the two block laws
-- statement:
--   The signal and the random coefficient sequences of the two sensing problems.
--
--   1. **Pulse shape (E3).** $\varphi:\mathbb R\to\mathbb R$ is continuous, vanishes outside $[0,1]$, is positive on $(0,1)$ and has $\int_0^1\varphi=1$.
--   2. **Pulsed signal (E2).** For coefficients $(m_i)_{i\ge0}$, $f(t)=\sum_{i\ge0}m_i\,\varphi(t-i)$, so that $\int_i^{i+1}f=m_i$ (E4). The sensor evolves under $\hat H(t)=f(t)\hat p$.
--   3. **Step signal (H2).** $f_{\mathrm{step}}(t)=m_{\lfloor t\rfloor}$ for $t\ge0$.
--   4. **Blocks (E5).** Given a law $q$ on $\mathbb R^T$, the coefficient sequence is the concatenation of i.i.d. blocks $m^{(1)},m^{(2)},\dots\sim q$ of length $T$.
--   5. **CV Learning Parity block law (F1).** For $s\in\{0,1\}^T$, $C_s=\{x\in\{0,1\}^T: x\cdot s\equiv0 \pmod 2\}$ and the block is $x$ uniform on $C_s$ (as a $0/1$ vector).
--   6. **CV Hypothesis Testing block law (G1).** For a distribution $p$ on $\{0,1\}^T$, draw $x\sim p$ and independent $b_1,\dots,b_T\sim\mathrm{Unif}[1/2,3/2]$; the block is $((-1)^{x_1}b_1,\dots,(-1)^{x_T}b_T)$.
--   7. $\|p-q\|_1=\sum_x|p(x)-q(x)|$, and $p,q$ have **matching marginals up to size $k$** if their marginals on every set of at most $k$ coordinates coincide.
--
--   These are the signals and hypotheses of Problems 1, 2, 14, 17, 19 and 56.
--
--   **Formalization Note** Coefficients are indexed from $0$ (the paper's $m_{i+1}$ is `m i`); distributions on $\{0,1\}^T$ are `PMF (Fin T → Bool)`; the block sequence law is Mathlib's infinite product measure.
-- source:
--   arXiv:2609.38678v1, Eqs. (3), (E1)-(E5), p. 4 and pp. 36-37; Eq. (H2), p. 46; Problem 14 / Eq. (F1), p. 40; Problem 19 / Eq. (G1) and the matching-marginal condition, p. 43

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic

/-!
# The pulsed signal and the two sensing problems' block laws

Eqs. (3)/(E2)–(E4), (H2), (F1), (G1) and the matching-marginal condition of Section G of
arXiv:2609.38678v1. Pulse coefficients are indexed from `0`: `m i` is the coefficient of the pulse
on `[i, i+1]` (the paper's `m_{i+1}`).
-/

namespace SqueezeSense

open MeasureTheory

/-- A pulse shape `φ` satisfying (E3): continuous, vanishing outside `[0,1]` (i.e. `supp φ ⊆ [0,1]`),
positive on `(0,1)`, with `∫₀¹ φ = 1`. -/
def IsPulseShape (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ (∀ t, t ∉ Set.Icc (0 : ℝ) 1 → φ t = 0) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < φ t) ∧ ∫ t in (0 : ℝ)..1, φ t = 1

/-- The pulsed signal (E2): `f(t) = Σ_{i ≥ 0} m_i φ(t - i)` (the paper's `Σ_{i ≥ 1} m_i φ(t - i + 1)`
with indices shifted by one). -/
noncomputable def pulsedSig (φ : ℝ → ℝ) (m : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' i : ℕ, m i * φ (t - i)

/-- The piecewise-constant signal (H2): `f_step(t) = m_i` for `t ∈ [i, i+1)`, `i ≥ 0`, and `0` for
`t < 0`. -/
noncomputable def stepSig (m : ℕ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then m ⌊t⌋₊ else 0

/-- Concatenating i.i.d. blocks `B 0, B 1, …` of length `T` into a coefficient sequence:
`m_{jT + i} = (B j) i`. -/
def blocksToSeq (T : ℕ) (B : ℕ → Fin T → ℝ) (i : ℕ) : ℝ :=
  if h : 0 < T then B (i / T) ⟨i % T, Nat.mod_lt _ h⟩ else 0

/-- The law of the coefficient sequence whose consecutive blocks of length `T` are i.i.d. with law
`q` (Eq. (E5)). -/
noncomputable def blockSignal (T : ℕ) (q : ProbabilityMeasure (Fin T → ℝ)) : Measure (ℕ → ℝ) :=
  (Measure.infinitePi (fun _ : ℕ => (q : Measure (Fin T → ℝ)))).map (blocksToSeq T)

/-- The parity class `C_s = {x ∈ {0,1}^T : x · s ≡ 0 (mod 2)}` (F1). -/
def parityClass {T : ℕ} (s : Fin T → Bool) : Finset (Fin T → Bool) :=
  Finset.univ.filter fun x => dotOdd x s = false

lemma zero_mem_parityClass {T : ℕ} (s : Fin T → Bool) : zeroStr T ∈ parityClass s := by
  simp [parityClass, dotOdd, dotNat, zeroStr]

/-- A bit string as a real vector of `0`s and `1`s. -/
def bitsToReal {T : ℕ} (x : Fin T → Bool) : Fin T → ℝ := fun i => bit (x i)

/-- The block law of the CV Learning Parity problem: `x` uniform on `C_s`, `m = x` (Problem 14). -/
noncomputable def parityLaw (T : ℕ) (s : Fin T → Bool) : ProbabilityMeasure (Fin T → ℝ) :=
  ProbabilityMeasure.map
    (⟨(PMF.uniformOfFinset (parityClass s) ⟨_, zero_mem_parityClass s⟩).toMeasure,
      inferInstance⟩ : ProbabilityMeasure (Fin T → Bool))
    (measurable_of_countable (bitsToReal (T := T))).aemeasurable

/-- The uniform law on the amplitude interval `[1/2, 3/2]`. -/
noncomputable def ampLaw : ProbabilityMeasure ℝ :=
  ⟨(volume : Measure ℝ).restrict (Set.Icc (1 / 2 : ℝ) (3 / 2)),
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩⟩

/-- The signed amplitudes `((-1)^{x_i} b_i)_i` of (G1). -/
def signedAmp {T : ℕ} (xb : (Fin T → Bool) × (Fin T → ℝ)) : Fin T → ℝ :=
  fun i => sgn (xb.1 i) * xb.2 i

lemma measurable_signedAmp {T : ℕ} : Measurable (signedAmp (T := T)) := by
  refine measurable_pi_lambda _ fun i => ?_
  have h1 : Measurable fun xb : (Fin T → Bool) × (Fin T → ℝ) => sgn (xb.1 i) :=
    (measurable_of_countable (fun x : Fin T → Bool => sgn (x i))).comp measurable_fst
  have h2 : Measurable fun xb : (Fin T → Bool) × (Fin T → ℝ) => xb.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact h1.mul h2

/-- The block law of the CV Hypothesis Testing problem (G1): `x ∼ p`, independent amplitudes
`b_i ∼ Unif[1/2, 3/2]`, and `m = ((-1)^{x_1} b_1, …, (-1)^{x_T} b_T)`. -/
noncomputable def htLaw {T : ℕ} (p : PMF (Fin T → Bool)) : ProbabilityMeasure (Fin T → ℝ) :=
  ProbabilityMeasure.map
    (⟨(p.toMeasure).prod (Measure.pi fun _ : Fin T => (ampLaw : Measure ℝ)), inferInstance⟩ :
      ProbabilityMeasure ((Fin T → Bool) × (Fin T → ℝ))) measurable_signedAmp.aemeasurable

/-- The `ℓ¹` distance `‖p - q‖₁ = Σ_x |p(x) - q(x)|` of two distributions on `{0,1}^T`. -/
noncomputable def l1Dist {T : ℕ} (p q : PMF (Fin T → Bool)) : ℝ :=
  ∑ x, |(p x).toReal - (q x).toReal|

/-- `p` and `q` have matching marginals up to size `k`: for every set `S` of at most `k`
coordinates, the marginals of `p` and `q` on `S` coincide. -/
def MatchingMarginals {T : ℕ} (k : ℕ) (p q : PMF (Fin T → Bool)) : Prop :=
  ∀ S : Finset (Fin T), S.card ≤ k →
    p.map (fun x (i : S) => x i) = q.map (fun x (i : S) => x i)

end SqueezeSense


