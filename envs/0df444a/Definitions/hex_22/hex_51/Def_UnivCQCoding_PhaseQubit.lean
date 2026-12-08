-- Prove2me | Definitions.hex_22.hex_51.Def_UnivCQCoding_PhaseQubit
-- name    : UnivCQCoding_PhaseQubit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:52.95791+00:00
-- url     : https://prove2.me/theorems/22517874-fe45-5d8e-9c65-a7ee781d75ca
-- title:
--   The phase-rotated qubit family $W_\theta$, $D(t\|p)$ and the channel-aware optimal exponent $E_{\rm aware}(R)$
-- statement:
--   Fix $0<p<1/2$. The channel $W:\{\pm\}\to|\psi_\pm\rangle\langle\psi_\pm|$ with $|\psi_\pm\rangle=\sqrt{1-p}\,|0\rangle\pm\sqrt p\,|1\rangle$ (7); the actual channel is $W_\theta(\pm)=U_\theta|\psi_\pm\rangle\langle\psi_\pm|U_\theta^\dagger$, $U_\theta=\mathrm{diag}(1,e^{i\theta})$, with the same unknown $\theta\in[0,2\pi]$ at every use. The error (8) of a code is $1-\frac1{M_n}\sum_m\operatorname{Tr}[\Lambda_mU_\theta^{\otimes n}\rho_{x^n(m)}(U_\theta^\dagger)^{\otimes n}]$.
--
--   $h(t)=-t\log t-(1-t)\log(1-t)$, $D(t\|p)=t\log(t/p)+(1-t)\log[(1-t)/(1-p)]$.
--
--   A sequence of codes has rate $R$ when $n^{-1}\log M_n\to R$, and lower error exponent $\liminf_n[-n^{-1}\log P_e]$ with $-\log 0=+\infty$. $E_{\rm aware}(R)$ is the supremum of the lower error exponent over rate-$R$ code sequences allowed to depend on $\theta$; here a length-$n$ code consists of $M_n$ distinct words in $\{+,-\}^n$ and a POVM.
--
--   **Formalization Note** $\{+,-\}$ is `Bool` (`true` is $+$). The error (8) is the average error of the memoryless channel $W_\theta$, since $U_\theta^{\otimes n}(\otimes_i\rho_{x_i})(U_\theta^\dagger)^{\otimes n}=\otimes_i U_\theta\rho_{x_i}U_\theta^\dagger$. $h$ is Mathlib's `Real.binEntropy` (natural log). `Eaware p θ R` is the operational quantity for the channel $W_\theta$: the supremum in the extended reals over all sequences (with distinct words and POVMs) of rate $R$; it is not replaced by the closed form (9), which the paper quotes from other work.
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, End Matters, eqs. (7)-(8), p. 7

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-!
# The phase-rotated qubit family and the channel-aware optimal exponent (End Matters, p. 7)

arXiv:2610.01941v1, End Matters, p. 7, eqs. (7)-(8).

* Fix `0 < p < 1/2`. The inputs are `{+, −}`, encoded as `Bool` (`true = +`). The states are
  `|ψ_±⟩ = √(1−p) |0⟩ ± √p |1⟩` (7), and the actual channel is
  `W_θ(±) = U_θ |ψ_±⟩⟨ψ_±| U_θ^†`, `U_θ = diag(1, e^{iθ})`, with the same unknown
  `θ ∈ [0, 2π]` at every channel use. So `U_θ |ψ_±⟩ = (√(1−p), ± e^{iθ} √p)`.
* The error (8) of a code, `1 − (1/M) ∑ₘ Tr[Λₘ U_θ^{⊗n} ρ_{xⁿ(m)} (U_θ^†)^{⊗n}]`, is the
  average error `errProb (phaseChannel p θ)` of the memoryless channel `W_θ`, because
  `U_θ^{⊗n} (⊗ᵢ ρ_{xᵢ}) (U_θ^†)^{⊗n} = ⊗ᵢ (U_θ ρ_{xᵢ} U_θ^†)`.
* `h(t) = −t log t − (1−t) log(1−t)` is `Real.binEntropy` (natural log), and
  `D(t‖p) = t log(t/p) + (1−t) log((1−t)/(1−p))` is `binKL t p`.
* A sequence of codes has rate `R` when `n⁻¹ log Mₙ → R`; its lower error exponent is
  `liminf_n [−n⁻¹ log P_e]` with `−log 0 = +∞`. `E_aware(R)` (p. 7) is the supremum of the
  lower error exponent of `W_θ` over all rate-`R` code sequences, which may depend on `θ`
  (here `θ` is fixed and the codes range over all codes). A length-`n` code of the End Matters
  consists of `Mₙ` **distinct** words in `{+,−}ⁿ` and positive operators `Λₘ` with
  `∑ₘ Λₘ = I`.
-/

/-- The rotated state vector `U_θ |ψ_±⟩ = (√(1−p), ± e^{iθ} √p)` (eq. (7)), `true = +`. -/
noncomputable def phaseVec (p θ : ℝ) (b : Bool) : Fin 2 → ℂ :=
  ![(Real.sqrt (1 - p) : ℂ),
    (if b then (1 : ℂ) else -1) * Complex.exp ((θ : ℂ) * Complex.I) * (Real.sqrt p : ℂ)]

/-- The phase-rotated qubit channel `W_θ(±) = U_θ |ψ_±⟩⟨ψ_±| U_θ^†` (p. 7). -/
noncomputable def phaseChannel (p θ : ℝ) (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec (phaseVec p θ b) (star (phaseVec p θ b))

/-- Binary relative entropy `D(t‖p) = t log(t/p) + (1−t) log((1−t)/(1−p))` (p. 7). -/
noncomputable def binKL (t p : ℝ) : ℝ :=
  t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p))

/-- `E_aware(R)` for the channel `W_θ` (p. 7): the supremum, over all sequences of codes
(`Mₙ` distinct words in `{+,−}ⁿ` and a POVM `{Λₘ}` for every `n`) of rate `R`
(`n⁻¹ log Mₙ → R`), of the lower error exponent `liminf_n −n⁻¹ log P_e^n(W_θ)`. The codes
may be chosen knowing `θ`. -/
noncomputable def Eaware (p θ R : ℝ) : EReal :=
  ⨆ (M : ℕ → ℕ) (word : (n : ℕ) → Fin (M n) → Fin n → Bool)
    (dec : (n : ℕ) → Fin (M n) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (_ : ∀ n, IsPOVM (dec n)) (_ : ∀ n, Function.Injective (word n))
    (_ : Filter.Tendsto (fun n : ℕ => Real.log (M n) / n) Filter.atTop (nhds R)),
    Filter.liminf (fun n => errExp n (errProb (phaseChannel p θ) (word n) (dec n)))
      Filter.atTop

end UnivCQCoding


