-- Prove2me | Definitions.hex_50.hex_c3.Def_HiddenCodeSampling_FourierFishing
-- name    : HiddenCodeSampling_FourierFishing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:32.916392+00:00
-- url     : https://prove2.me/theorems/50c3fbc8-189b-557d-98c8-6afc2d3742dc
-- title:
--   The Fourier-fishing oracle model: labels, decoder, MeanTest and PeakVerification
-- statement:
--   Fix $k\ge1$ logical qubits and $n=k+m$ physical qubits. Alice chooses an invertible matrix $T_X\in\mathbb F_2^{n\times n}$; with $a_i=T_X^{-1}e_i$ the code is $C_Z=\mathbb F_2^n$, $C_X=\mathrm{Span}\{a_1,\dots,a_k\}$ (Eq. (61)-(62)), the first $k$ rows of $T_X$ form $L_X$ and the last $m$ rows form $H_X$, so $\ker H_X=C_X$ and $|\ker H_X|=r=2^k$. A raw sample $x\in\mathbb F_2^n$ is labelled $T_Xx=(\ell,s)$ with **logical outcome** $\ell\in\mathbb F_2^k$ and **syndrome** $s\in\mathbb F_2^m$.
--
--   For a Boolean function $f:\mathbb F_2^n\to\{\pm1\}$ the Fourier coefficients and the Fourier-sampling distribution are
--
--   $$
--   \hat f(x)=2^{-n}\sum_{v\in\mathbb F_2^n}f(v)(-1)^{v\cdot x},\qquad p_f(x)=\hat f(x)^2 .
--   $$
--
--   Alice's **maximum-likelihood decoder** chooses $D(s)\in\arg\max_{\ell\in\mathbb F_2^k}p_f(T_X^{-1}(\ell,s))$ (Eq. (65)). On a batch $x_1,\dots,x_M$:
--
--   1. **MeanTest** with tolerance $\tau$ accepts iff $|\tilde\mu(z)|\le\tau$ for every $z\in\mathbb F_2^n$ with $1\le|z|\le2$, where $\tilde\mu(z)=\frac1M\sum_{i=1}^M(-1)^{z\cdot x_i}$ (Eq. (66));
--   2. **PeakVerification** accepts iff at least a fraction $4/(3\cdot2^k)$ of the samples satisfy $\ell_i=D(s_i)$;
--   3. Alice **accepts** iff both tests pass on the same batch.
--
--   A **classical prover** is a randomized adaptive algorithm that queries $f$ and outputs $M$ raw strings; it receives no information about $T_X$, $C_X$ or $D$. Its acceptance probability is over a uniformly random $f$ and its coins. **Honest Bob** submits $M$ independent outputs of the honest circuit (one coherent query each); his acceptance probability is over $f$ and the samples. Finally $M=\lceil Cn^2\ln n\rceil$ is the sample size of Theorem 6.2.
--
--   **Formalization Note** $n$ is written $k+m$. The decoder's ties have positive probability, so a decoder rule is any function choosing, for every oracle and syndrome, a maximizer; statements quantify over every such rule.
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 6.1, pp. 29-30 (PDF 29-30), Eq. (59)-(66); Definition 2.8, p. 6

import Mathlib
import Definitions.hex_fc.hex_b1.Def_HiddenCodeSampling_Basic
import Definitions.hex_d4.hex_1c.Def_HiddenCodeSampling_QueryModel
import Definitions.hex_60.hex_b0.Def_HiddenCodeSampling_Circuits

namespace HiddenCodeSampling

/-!
# The Fourier-fishing oracle model of Section 6.1

arXiv:2510.05262v2, Section 6.1, pp. 29–30 (PDF 29–30), Eq. (59)–(66); Definition 2.8, p. 6.

Fix `k ≥ 1` logical qubits and `n = k + m` physical qubits with `m ≥ 1`. Alice chooses an invertible
`T_X ∈ 𝔽₂^{n×n}` (Eq. (62): `T_X a_i = e_i`, so `C_X = Span{a_1, …, a_k} = T_X^{−1}(𝔽₂^k × 0)`,
`C_Z = 𝔽₂ⁿ`, the first `k` rows of `T_X` are `L_X` and the last `m` rows are `H_X`, `ker H_X = C_X`).
A raw sample `x ∈ 𝔽₂ⁿ` is labelled `T_X x = (ℓ, s)` with logical outcome `ℓ ∈ 𝔽₂^k` and syndrome
`s ∈ 𝔽₂^m`. The oracle is a uniformly random `f : 𝔽₂ⁿ → {±1}`, with Fourier coefficients
`f̂(x) = 2^{−n} ∑_v f(v)(−1)^{v·x}` and Fourier distribution `p_f(x) = f̂(x)²` (Eq. (60)). Alice's
decoder is `D(s) = argmax_ℓ p_f(T_X^{−1}(ℓ, s))` (Eq. (65)). MeanTest (Eq. (66)) checks
`|µ̃(z)| ≤ τ` for every `z` with `1 ≤ |z| ≤ 2`, where `µ̃(z) = M^{−1} ∑_i (−1)^{z·x_i}`;
PeakVerification accepts if at least a fraction `4/(3·2^k)` of the samples satisfy `ℓ_i = D(s_i)`.

**Formalization Note.**
* `n` is written `k + m`; a raw vector is `Fin (k + m) → ZMod 2`; `T_X` is an element of
  `GL (Fin (k+m)) (ZMod 2)` acting by matrix–vector multiplication; `ℓ` is the first `k`
  coordinates of `T_X x` and `s` the last `m`. The vectors `a_i = T_X^{−1} e_i` are determined by
  `T_X`, and every invertible matrix arises from some independent `a_1, …, a_k`, so quantifying over
  `T_X` is quantifying over Alice's private choices.
* The argmax in (65) needs a tie rule, and ties have positive probability. `IsMLDecoderRule T Dec`
  says that for every oracle `f`, `Dec f` picks a maximizer for every syndrome; statements quantify
  over every such rule (in particular over every fixed deterministic tie rule).
* Probabilities over `f` are uniform averages over all `2^{2^n}` functions; the classical prover's
  coins enter through `RandProver.successProb`.
-/

/-- A raw sample `x ∈ 𝔽₂ⁿ`, `n = k + m`. -/
abbrev RawVec (k m : ℕ) := Fin (k + m) → ZMod 2

/-- A Boolean function `f : 𝔽₂ⁿ → {+1, −1}`. -/
abbrev BoolOracle (k m : ℕ) := RawVec k m → ℤˣ

/-- The logical outcome `ℓ ∈ 𝔽₂^k`: the first `k` bits of `T_X x` (Definition 2.8, Eq. (8)). -/
def labelOf {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) (x : RawVec k m) : Fin k → ZMod 2 :=
  fun i => Matrix.mulVec (T : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2)) x (Fin.castAdd m i)

/-- The syndrome `s ∈ 𝔽₂^m`: the last `m = n − k` bits of `T_X x`, i.e. `s = H_X x`. -/
def syndOf {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) (x : RawVec k m) : Fin m → ZMod 2 :=
  fun j => Matrix.mulVec (T : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2)) x (Fin.natAdd k j)

/-- The raw string `T_X^{−1}(ℓ, s)` with logical outcome `ℓ` and syndrome `s`. -/
def rawOf {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) (ℓ : Fin k → ZMod 2) (s : Fin m → ZMod 2) :
    RawVec k m :=
  Matrix.mulVec ((T⁻¹ : GL (Fin (k + m)) (ZMod 2)) : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2))
    (Fin.append ℓ s)

/-- The Fourier coefficient `f̂(x) = 2^{−n} ∑_{v ∈ 𝔽₂ⁿ} f(v)(−1)^{v·x}` (Eq. (60)). -/
noncomputable def fourierCoeff {k m : ℕ} (f : BoolOracle k m) (x : RawVec k m) : ℝ :=
  ((2 : ℝ) ^ (k + m))⁻¹ * ∑ v, pm (f v) * chi (dot v x)

/-- The Fourier-sampling distribution `p_f(x) = |f̂(x)|²` (Eq. (60)). -/
noncomputable def fourierProb {k m : ℕ} (f : BoolOracle k m) (x : RawVec k m) : ℝ :=
  (fourierCoeff f x) ^ 2

/-- `D` is a maximum-likelihood decoder for `f` (Eq. (65)): for every syndrome `s`, `D(s)` maximizes
`ℓ ↦ p_f(T_X^{−1}(ℓ, s))`. -/
def IsMLDecoder {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) (f : BoolOracle k m)
    (D : (Fin m → ZMod 2) → Fin k → ZMod 2) : Prop :=
  ∀ s ℓ, fourierProb f (rawOf T ℓ s) ≤ fourierProb f (rawOf T (D s) s)

/-- A decoder rule: for every oracle `f`, a maximum-likelihood decoder `Dec f` for `f` (with some
tie rule). -/
def IsMLDecoderRule {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2))
    (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2) : Prop :=
  ∀ f, IsMLDecoder T f (Dec f)

/-- The empirical mean `µ̃(z) = M^{−1} ∑_{i=1}^M (−1)^{z·x_i}` of the check `z` on the batch `xs`
(Eq. (66)). -/
noncomputable def empMean {ι : Type} [Fintype ι] {M : ℕ} (xs : Fin M → ι → ZMod 2) (z : ι → ZMod 2) :
    ℝ :=
  (∑ i, chi (dot z (xs i))) / (M : ℝ)

/-- MeanTest with the checks of weight one and two (Eq. (66)): `|µ̃(z)| ≤ τ` for every `z ∈ 𝔽₂ⁿ`
with `1 ≤ |z| ≤ 2`. -/
def MeanTest12 {n M : ℕ} (τ : ℝ) (xs : Fin M → Fin n → ZMod 2) : Prop :=
  ∀ z : Fin n → ZMod 2, 1 ≤ wt z → wt z ≤ 2 → |empMean xs z| ≤ τ

open Classical in
/-- The number of samples of the batch whose logical outcome agrees with the decoder's prediction
from their syndrome: `#{i : ℓ_i = D(s_i)}`. -/
noncomputable def peakCount {k m M : ℕ} (T : GL (Fin (k + m)) (ZMod 2))
    (D : (Fin m → ZMod 2) → Fin k → ZMod 2) (xs : Fin M → RawVec k m) : ℕ :=
  (Finset.univ.filter fun i => labelOf T (xs i) = D (syndOf T (xs i))).card

/-- PeakVerification (p. 30): at least a fraction `4/(3·2^k)` of the `M` samples satisfy
`ℓ_i = D(s_i)`. -/
def PeakVerification {k m M : ℕ} (T : GL (Fin (k + m)) (ZMod 2))
    (D : (Fin m → ZMod 2) → Fin k → ZMod 2) (xs : Fin M → RawVec k m) : Prop :=
  4 / (3 * (2 : ℝ) ^ k) * (M : ℝ) ≤ (peakCount T D xs : ℝ)

/-- Alice accepts the batch: MeanTest with tolerance `τ` and PeakVerification with decoder `D`, on
the same batch (p. 30). -/
def Accepts {k m M : ℕ} (τ : ℝ) (T : GL (Fin (k + m)) (ZMod 2))
    (D : (Fin m → ZMod 2) → Fin k → ZMod 2) (xs : Fin M → RawVec k m) : Prop :=
  MeanTest12 τ xs ∧ PeakVerification T D xs

/-- A classical prover (classical Bob) in the oracle model: a randomized adaptive algorithm querying
`f` and outputting a batch of `M` raw strings. It is given `C_Z = 𝔽₂ⁿ`, which carries no
information, and no access to `T_X`, `C_X` or `D`. -/
abbrev ClassicalProver (Ω : Type) [Fintype Ω] (k m M : ℕ) :=
  RandProver Ω (RawVec k m) ℤˣ (Fin M → RawVec k m)

/-- `Pr[accept]` for a classical prover in the Section 6.1 model: over the uniformly random oracle
`f` and the prover's coins, Alice's decoder being `Dec f`. -/
noncomputable def classicalAcceptProb {k m M : ℕ} {Ω : Type} [Fintype Ω] (τ : ℝ)
    (T : GL (Fin (k + m)) (ZMod 2)) (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2)
    (P : ClassicalProver Ω k m M) : ℝ :=
  unifAvg fun f : BoolOracle k m => P.successProb f (Accepts τ T (Dec f))

/-- `Pr[accept]` for honest Bob in the Section 6.1 model: over the uniformly random oracle `f` and
`M` independent runs of the honest circuit (one coherent query each), Alice's decoder being
`Dec f`. -/
noncomputable def honestAcceptProb {k m : ℕ} (M : ℕ) (τ : ℝ) (T : GL (Fin (k + m)) (ZMod 2))
    (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2) : ℝ :=
  unifAvg fun f : BoolOracle k m =>
    ∑ xs : Fin M → RawVec k m, honestBatchProb f xs * ind (Accepts τ T (Dec f) xs)

/-- The sample size `M = ⌈C n² log n⌉` of Theorem 6.2 (natural logarithm). -/
noncomputable def sampleSize (C : ℝ) (n : ℕ) : ℕ :=
  ⌈C * (n : ℝ) ^ 2 * Real.log n⌉₊

end HiddenCodeSampling


