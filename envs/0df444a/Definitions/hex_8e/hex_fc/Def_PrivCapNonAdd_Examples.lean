-- Prove2me | Definitions.hex_8e.hex_fc.Def_PrivCapNonAdd_Examples
-- name    : PrivCapNonAdd_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:44.768822+00:00
-- url     : https://prove2.me/theorems/8efc1cc6-0e1b-57da-89d3-f23bf009293b
-- title:
--   Lemma 2's random measurement, unitary 2-designs, the depolarizing channel and the measure-and-prepare channel
-- statement:
--   * **Lemma 2's random variable**: for a state $\rho$ on $\mathbb C^r\otimes\mathbb C^s$, an orthonormal basis $\{|b_j\rangle\}$ of $\mathbb C^r$ (the columns of a unitary $B$) and $U\in U(\mathbb C^r\otimes\mathbb C^s)$, $\Pr\{J=j\mid U\}=\langle b_j|\operatorname{Tr}_sU\rho U^\dagger|b_j\rangle$.
--   * **Unitary 2-design** (Remark 3, [26]): a probability measure $\mu$ on $U(\mathbb C^n)$ with $\int(U\otimes U)X(U\otimes U)^\dagger d\mu=\int(U\otimes U)X(U\otimes U)^\dagger d\mathrm{Haar}$ for every operator $X$ on $\mathbb C^n\otimes\mathbb C^n$.
--   * **Depolarizing channel** (p. 3): $\mathcal D_q(\rho)=(1-q)\rho+q\,\mathbb 1/d$ on $\mathbb C^d$, given by the Kraus operators $\sqrt{1-q}\,\mathbb 1$ and $\sqrt{q/d}\,|i\rangle\langle j|$.
--   * **Measure-and-prepare channel** (p. 4): for orthonormal bases $\mathcal B_\nu=(b^{(\nu)}_1,\dots,b^{(\nu)}_d)$ of $\mathbb C^d$, $\nu=1,\dots,n$ (the columns of unitaries $B_\nu$), $\mathcal N(\rho)=\sum_\nu\sum_i\frac1n\langle b^{(\nu)}_i|\rho|b^{(\nu)}_i\rangle|i\rangle\langle i|^B\otimes|\nu\rangle\langle\nu|^{B'}$ from $\mathbb C^d$ to $\mathbb C^d\otimes\mathbb C^n$, given by the Kraus operators $\frac1{\sqrt n}|i\rangle|\nu\rangle\langle b^{(\nu)}_i|$. Also defined is $H(\mathcal B_\nu|\rho)=-\sum_i\langle b^{(\nu)}_i|\rho|b^{(\nu)}_i\rangle\log_2\langle b^{(\nu)}_i|\rho|b^{(\nu)}_i\rangle$.
--
--   **Formalization Note** The 2-design condition is stated entrywise. This avoids a norm on matrices, and every integrand is a continuous function on the compact unitary group. Both channels are ordinary channels, given by their Kraus isometries.
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, p. 5 (Lemma 2), p. 6 (Remark 3), p. 3 (depolarizing channel), pp. 3–4 (measure-and-prepare channel)

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel

/-!
# Random measurements, unitary 2-designs, the depolarizing channel and the large-violation channel

Li, Winter, Zou, Guo, *The private capacity of quantum channels is not additive*,
arXiv:0903.4308v2, p. 5 (Lemma 2), p. 6 (Remark 3: unitary 2-designs), p. 3 (depolarizing channel
`𝒟_q`), pp. 3–4 (the measure-and-prepare channel of the large-violation example).

* **Lemma 2's random variable** `J`: for a state `ρ` on `ℂ^r ⊗ ℂ^s`, a fixed orthonormal basis
  `{|b_j⟩}` of `ℂ^r` (the columns of a unitary `B`) and `U ∈ U(ℂ^r ⊗ ℂ^s)`,
  `Pr{J = j | U} = ⟨b_j| Tr_s UρU† |b_j⟩`.
* **Unitary 2-design** (p. 6, [26]): a probability measure `μ` on `U(ℂ^n)` whose second moment
  agrees with Haar's, `∫ U^{⊗2} X U^{†⊗2} dμ = ∫ U^{⊗2} X U^{†⊗2} dHaar` for every operator `X` on
  `ℂ^n ⊗ ℂ^n` (entrywise).
* **Depolarizing channel** (p. 3) `𝒟_q(ρ) = (1 − q)ρ + q 𝟙/d` on `ℂ^d`, by the Kraus operators
  `√(1 − q) 𝟙` and `√(q/d) |i⟩⟨j|` (`i, j < d`).
* **Measure-and-prepare channel** (p. 4): for orthonormal bases `ℬ_ν = (b^{(ν)}_1, …, b^{(ν)}_d)`
  of `ℂ^d` (`ν < n`, the columns of unitaries `B_ν`),
  `𝒩(ρ) = Σ_ν Σ_i (1/n) ⟨b^{(ν)}_i|ρ|b^{(ν)}_i⟩ |i⟩⟨i|^B ⊗ |ν⟩⟨ν|^{B'}` from `ℂ^d` to `ℂ^d ⊗ ℂ^n`, by
  the Kraus operators `(1/√n) |i⟩|ν⟩⟨b^{(ν)}_i|`; and the Shannon entropy
  `H(ℬ_ν|ρ) = −Σ_i ⟨b^{(ν)}_i|ρ|b^{(ν)}_i⟩ log₂ ⟨b^{(ν)}_i|ρ|b^{(ν)}_i⟩` of measuring `ρ` in `ℬ_ν`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace PrivCapNonAdd

variable {r s n : Type} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
  [Fintype n] [DecidableEq n]

/-- Lemma 2: `Pr{J = j | U} = ⟨b_j| Tr_s UρU† |b_j⟩`, the outcome distribution of measuring the
`ℂ^r` part of `UρU†` in the orthonormal basis `b_j = B|j⟩` (`B` unitary). -/
def randMeasDist (B : Ud r) (ρ : Matrix (r × s) (r × s) ℂ) (U : Ud (r × s)) (j : r) : ℝ :=
  (((B : Matrix r r ℂ)ᴴ * ptrace2 (conj U ρ) * (B : Matrix r r ℂ)) j j).re

/-- `(U ⊗ U) X (U ⊗ U)†` for an operator `X` on `ℂ^n ⊗ ℂ^n`. -/
def twirl2 (U : Ud n) (X : Matrix (n × n) (n × n) ℂ) : Matrix (n × n) (n × n) ℂ :=
  kron (U : Matrix n n ℂ) (U : Matrix n n ℂ) * X * (kron (U : Matrix n n ℂ) (U : Matrix n n ℂ))ᴴ

/-- A **unitary 2-design** (Remark 3, [26]): `∫ (U ⊗ U) X (U ⊗ U)† dμ = ∫ (U ⊗ U) X (U ⊗ U)† dHaar`
for every operator `X` on `ℂ^n ⊗ ℂ^n` (entrywise). -/
def IsTwoDesign (μ : Measure (Ud n)) : Prop :=
  ∀ (X : Matrix (n × n) (n × n) ℂ) (i j : n × n),
    ∫ U, twirl2 U X i j ∂μ = ∫ U, twirl2 U X i j ∂haarU n

/-- Kraus operators of the depolarizing channel `𝒟_q(ρ) = (1 − q)ρ + q 𝟙/d` on `ℂ^d`:
`√(1 − q) 𝟙` and `√(q/d) |i⟩⟨j|`. -/
def depolKraus (q : ℝ) (d : ℕ) : Option (Fin d × Fin d) → Matrix (Fin d) (Fin d) ℂ
  | none => ((Real.sqrt (1 - q) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  | some ij => ((Real.sqrt (q / d) : ℝ) : ℂ) • Matrix.single ij.1 ij.2 1

/-- **The depolarizing channel** `𝒟_q(ρ) = (1 − q)ρ + q 𝟙/d` on `ℂ^d` (p. 3), `q ∈ [0, 1]`. -/
def depol (q : ℝ) (d : ℕ) : LChannel (Fin d) (Fin d) :=
  LChannel.ofIso (krausIso (depolKraus q d))

/-- Kraus operators `(1/√n) |i⟩|ν⟩⟨b^{(ν)}_i|` of the measure-and-prepare channel (p. 4), with
`b^{(ν)}_i` the `i`-th column of the unitary `B ν`. -/
def mpKraus {d m : ℕ} (B : Fin m → Ud (Fin d)) (νi : Fin m × Fin d) :
    Matrix (Fin d × Fin m) (Fin d) ℂ :=
  fun y x => if y.1 = νi.2 ∧ y.2 = νi.1 then
    ((Real.sqrt m)⁻¹ : ℂ) * star ((B νi.1 : Matrix (Fin d) (Fin d) ℂ) x νi.2) else 0

/-- **The measure-and-prepare channel** of the large-violation example (p. 4), from `ℂ^d` to
`ℂ^d ⊗ ℂ^n`: `𝒩(ρ) = Σ_ν Σ_i (1/n) ⟨b^{(ν)}_i|ρ|b^{(ν)}_i⟩ |i⟩⟨i|^B ⊗ |ν⟩⟨ν|^{B'}`. -/
def mpChannel {d m : ℕ} (B : Fin m → Ud (Fin d)) : LChannel (Fin d) (Fin d × Fin m) :=
  LChannel.ofIso (krausIso (mpKraus B))

/-- `H(ℬ_ν|ρ) = −Σ_i ⟨b^{(ν)}_i|ρ|b^{(ν)}_i⟩ log₂ ⟨b^{(ν)}_i|ρ|b^{(ν)}_i⟩` (p. 3), the Shannon entropy
of measuring `ρ` in the orthonormal basis given by the columns of `B`. -/
def basisEntropy {d : ℕ} (B : Ud (Fin d)) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  shannon fun i => (((B : Matrix (Fin d) (Fin d) ℂ)ᴴ * ρ * (B : Matrix (Fin d) (Fin d) ℂ)) i i).re

end PrivCapNonAdd


