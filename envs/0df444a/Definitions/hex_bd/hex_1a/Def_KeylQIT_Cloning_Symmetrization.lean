-- Prove2me | Definitions.hex_bd.hex_1a.Def_KeylQIT_Cloning_Symmetrization
-- name    : KeylQIT_Cloning_Symmetrization
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:24.815641+00:00
-- url     : https://prove2.me/theorems/bd1a2807-1ea5-5a9f-a4a7-7816c8578149
-- title:
--   The actions $\alpha_p$, $\beta_q$, $\gamma_U$ (7.11)–(7.15) and the full symmetrization $\bar T$ (7.16)
-- statement:
--   For a map $T:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H^{\otimes N})$, $\mathcal H=\mathbb C^d$:
--
--   - $\alpha_p(T)(A)=V_p^*T(A)V_p$ for $p\in S_N$ (7.11);
--   - $\beta_q(T)(A)=T(V_q^*AV_q)$ for $q\in S_M$ (7.12);
--   - $\gamma_U(T)(A)=U^{*\otimes N}\,T(U^{\otimes M}AU^{*\otimes M})\,U^{\otimes N}$ for $U\in U(d)$ (7.15);
--   - $\bar T=\frac1{N!M!}\sum_{p\in S_N}\sum_{q\in S_M}\int_{U(d)}\alpha_p\beta_q\gamma_U(T)\,dU$ (7.16), with $dU$ the normalized Haar measure on $U(d)$.
--
--   **Formalization Note** $V_p$ is the published `permMatrix` and $dU$ the published normalized Haar measure `MixedCloning.Optimal.haar d`. The operator-valued integral is taken entrywise; the integrands are continuous functions of $U$ on the compact group, hence integrable.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 7.1.2, Equations (7.11)–(7.16), p. 96

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_46.hex_df.Def_KeylQIT_Cloning_Basic

/-!
# The symmetry actions (7.11)–(7.15) and the full symmetrization `T̄` (7.16)

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1,
Subsection 7.1.2, p. 96.

For a map `T : B(H^{⊗M}) → B(H^{⊗N})` (Heisenberg picture), `H = ℂ^d`:
* `α_p(T)(A) = V_p^* T(A) V_p` for `p ∈ S_N` (7.11),
* `β_q(T)(A) = T(V_q^* A V_q)` for `q ∈ S_M` (7.12),
* `γ_U(T)(A) = U^{*⊗N} T(U^{⊗M} A U^{*⊗M}) U^{⊗N}` for `U ∈ U(d)` (7.15),
* `T̄ = (1/(N! M!)) Σ_{p ∈ S_N} Σ_{q ∈ S_M} ∫_{U(d)} α_p β_q γ_U(T) dU` (7.16), with `dU` the
  normalized Haar measure on `U(d)` (`MixedCloning.Optimal.haar d`, total mass one). The
  operator-valued integral is taken entrywise.
`V_p` is the published permutation unitary `MixedCloning.Optimal.permMatrix`.
-/

noncomputable section

namespace KeylQIT.Cloning

open Matrix MixedCloning.Optimal MeasureTheory
open scoped Matrix

/-- `α_p(T)(A) = V_p^* T(A) V_p`, `p ∈ S_N` (7.11): permutation of the input systems. -/
def alphaAct {d N M : ℕ} (p : Equiv.Perm (Fin N))
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : Op (Word (Fin d) M) → Op (Word (Fin d) N) :=
  fun A => (permMatrix (a := Fin d) N p)ᴴ * T A * permMatrix (a := Fin d) N p

/-- `β_q(T)(A) = T(V_q^* A V_q)`, `q ∈ S_M` (7.12): permutation of the output systems. -/
def betaAct {d N M : ℕ} (q : Equiv.Perm (Fin M))
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : Op (Word (Fin d) M) → Op (Word (Fin d) N) :=
  fun A => T ((permMatrix (a := Fin d) M q)ᴴ * A * permMatrix (a := Fin d) M q)

/-- `γ_U(T)(A) = U^{*⊗N} T(U^{⊗M} A U^{*⊗M}) U^{⊗N}`, `U ∈ U(d)` (7.15): local unitary rotation. -/
def gammaAct {d N M : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : Op (Word (Fin d) M) → Op (Word (Fin d) N) :=
  fun A => (tensorPower N (U : Op (Fin d)))ᴴ *
    T (tensorPower M (U : Op (Fin d)) * A * (tensorPower M (U : Op (Fin d)))ᴴ) *
    tensorPower N (U : Op (Fin d))

/-- The full symmetrization (7.16),
`T̄ = (1/(N! M!)) Σ_{p ∈ S_N} Σ_{q ∈ S_M} ∫_{U(d)} α_p β_q γ_U(T) dU`, with the normalized Haar
measure on `U(d)`; the integral is taken entrywise. -/
def symmetrize {d N M : ℕ} (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) :
    Op (Word (Fin d) M) → Op (Word (Fin d) N) :=
  fun A => Matrix.of fun x y =>
    ((Nat.factorial N * Nat.factorial M : ℕ) : ℂ)⁻¹ *
      ∑ p : Equiv.Perm (Fin N), ∑ q : Equiv.Perm (Fin M),
        ∫ U, alphaAct p (betaAct q (gammaAct U T)) A x y ∂(haar d)

end KeylQIT.Cloning


