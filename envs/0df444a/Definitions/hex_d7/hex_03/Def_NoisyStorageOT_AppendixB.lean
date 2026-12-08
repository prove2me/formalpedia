-- Prove2me | Definitions.hex_d7.hex_03.Def_NoisyStorageOT_AppendixB
-- name    : NoisyStorageOT_AppendixB
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:37.065199+00:00
-- url     : https://prove2.me/theorems/d70320d5-5b40-5345-9413-82713854e4f9
-- title:
--   Appendix B: $p^M_b$ and $B(M)$ (Eq. (B1), Helstrom constant corrected), mixtures $\alpha M_1+\beta M_2$, $gMg^\dagger$, $\{gFg^\dagger\}$ and $C(F)$
-- statement:
--   A measurement on a qubit is $M=\{F_k\}_{k\in K}$, with $K$ finite and $\sum_kF_k^\dagger F_k=I$. Let $r\in[0,1]$.
--
--   1. **$p^M_b$ (Eq. (B1)).** Bob measures with $M$, stores the post-measurement qubit in $\mathcal N_r$, and after learning the basis $b$ decodes the bit from the outcome $k$ and the qubit. $p^M_b$ is his optimal success probability: the guessing probability $P_g(X|S(\sigma_b))$ for $S(\rho)=\sum_k|k\rangle\langle k|\otimes\mathcal N_r(F_k\rho F_k^\dagger)$. By Helstrom's formula $p^M_b=\sum_kp_{k|b}\big(\tfrac12+\tfrac12\|p_{0|kb}\mathcal N(\tilde\sigma^k_{0,b})-p_{1|kb}\mathcal N(\tilde\sigma^k_{1,b})\|_{tr}\big)=\tfrac12+\tfrac14\sum_k\|\mathcal N_r(F_k(\sigma_{0,b}-\sigma_{1,b})F_k^\dagger)\|_{tr}$.
--   2. $B(M)=p^M_++p^M_\times$.
--   3. **Claim 1.** The mixture is $\alpha M_1+\beta M_2=\{\sqrt\alpha F^1_k\}\cup\{\sqrt\beta F^2_k\}$, with outcome set $K_1\sqcup K_2$.
--   4. **Claim 2.** $gMg^\dagger=\{gF_kg^\dagger\}$.
--   5. **Claim 3.** For $F\ne0$, the measurement proportional to $\{gFg^\dagger:g\in G\}$ is $\{gFg^\dagger/\sqrt{2\mathrm{Tr}(F^\dagger F)}\}_{g\in G}$. It is a measurement because $\sum_{g\in G}gAg^\dagger=2\mathrm{Tr}(A)I$.
--   6. **$C(F)$ (p. 12).** $C(F)=\sum_b\|rF(\sigma_{0,b}-\sigma_{1,b})F+(1-r)\mathrm{Tr}(F(\sigma_{0,b}-\sigma_{1,b})F)I/2\|_{tr}$, where $\sigma_{0,+}-\sigma_{1,+}=Z$ and $\sigma_{0,\times}-\sigma_{1,\times}=X$. It is maximized over the feasible set $F\succeq0$, $\mathrm{Tr}F^2=\tfrac12$ (Eq. (B2) and $4\mathrm{Tr}(FF)=2$, p. 11). A maximizer is a feasible $F$ with $C(F')\le C(F)$ for every feasible $F'$.
--
--   **Formalization Note (correction).** (B1) prints $\tfrac14$ where Helstrom's formula has $\tfrac12$. With $\tfrac14$, storing the qubit would give $p_b=(2+r)/4$, not the $(1+r)/2$ of Theorem 2, and the Breidbart measurement would not give $\tfrac12+\tfrac1{2\sqrt2}$. $p^M_b$ is therefore defined as what (B1) describes in words, Bob's optimal success probability. This definition also needs no division by $p_{k|b}$ or $p_{k|xb}$ at outcomes of probability $0$.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Appendix B, pp. 10-12

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing

/-!
# Appendix B: the success probabilities `p^M_b`, `B(M)`, mixtures, Pauli conjugates and `C(F)`

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3, Appendix B,
pp. 10-12.

* p. 10: "Any intermediate measurement `P` that Bob may perform can be characterized by a set of
  measurement operators `{F_k}` such that `∑_k F_k† F_k = I`. … The probability that Bob succeeds
  in decoding the bit after the announcement of the basis is given by the average of
  probabilities (over all outcomes `k`) that conditioned on the fact that he obtained outcome `k`
  he correctly decodes the bit. That is for `b ∈ {+,×}`
  `p_b = ∑_k p_{k|b} (1/2 + 1/4 ‖p_{0|kb} N(σ̃^k_{0,b}) − p_{1|kb} N(σ̃^k_{1,b})‖_tr)` (B1)."
* "For any measurement `M = {F_k}`, let `B(M) = p^M_+ + p^M_×`."
* Claim 1: "`αM_1 + βM_2 := {√α F^1_k} ∪ {√β F^2_k}`"; Claim 2: "`gMg†`", `G = {I, X, Z, XZ}`;
  Claim 3: "a measurement proportional to `{gFg† | g ∈ G}`".
* p. 12: "`C(F) := ∑_b ‖r(F(σ_{0,b} − σ_{1,b})F) + (1 − r) Tr(F(σ_{0,b} − σ_{1,b})F) I/2‖_tr`."

Encoding and repair. `p^M_b` is defined as what (B1) describes in words: Bob's optimal
probability of decoding the bit from the outcome `k` and the depolarized post-measurement qubit,
i.e. `P_g(X|S(σ_b))` for `S(ρ) = ∑_k |k⟩⟨k| ⊗ N(F_k ρ F_k†)`. By Helstrom's formula this equals
`∑_k p_{k|b}(1/2 + 1/2 ‖p_{0|kb} N(σ̃^k_{0,b}) − p_{1|kb} N(σ̃^k_{1,b})‖_tr)`; the coefficient `1/4`
printed in (B1) is a typo for `1/2` (with `1/4`, storing the qubit would give `p_b = (2 + r)/4`,
not the `(1 + r)/2` of Theorem 2). This form needs no division by the probability of an outcome.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

/-- A measurement `M = {F_k}_{k∈K}` on a qubit (measurement operators with post-measurement
states): `∑_k F_k† F_k = I`. -/
def IsMeas {K : Type} [Fintype K] (F : K → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∑ k, (F k)ᴴ * F k = 1

/-- The attack "measure with `{F_k}`, then store the post-measurement qubit in `N_r`":
`ρ ↦ ∑_k |k⟩⟨k| ⊗ N_r(F_k ρ F_k†)`. -/
noncomputable def depolMeas (r : ℝ) {K : Type} [Fintype K] [DecidableEq K]
    (F : K → Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (K × Fin 2) (K × Fin 2) ℂ :=
  ∑ k, cproj k ⊗ₖ depol r (F k * ρ * (F k)ᴴ)

/-- `p^M_b` (Eq. (B1)): Bob's optimal success probability of decoding the bit encoded in basis
`b` after the measurement `M = {F_k}` and the storage noise `N_r`. -/
noncomputable def succProb (r : ℝ) {K : Type} [Fintype K] [DecidableEq K]
    (F : K → Matrix (Fin 2) (Fin 2) ℂ) (b : Basis) : ℝ :=
  PgBasis (depolMeas r F) b

/-- `B(M) = p^M_+ + p^M_×`. -/
noncomputable def Bval (r : ℝ) {K : Type} [Fintype K] [DecidableEq K]
    (F : K → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  succProb r F .plus + succProb r F .cross

/-- The mixture `αM_1 + βM_2 := {√α F^1_k} ∪ {√β F^2_k}` (Claim 1), with outcome set `K_1 ⊕ K_2`. -/
noncomputable def mixMeas {K₁ K₂ : Type} (α : ℝ) (F₁ : K₁ → Matrix (Fin 2) (Fin 2) ℂ) (β : ℝ)
    (F₂ : K₂ → Matrix (Fin 2) (Fin 2) ℂ) : K₁ ⊕ K₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  Sum.elim (fun k => ((Real.sqrt α : ℝ) : ℂ) • F₁ k) (fun k => ((Real.sqrt β : ℝ) : ℂ) • F₂ k)

/-- The conjugated measurement `gMg† = {g F_k g†}` (Claim 2). -/
def conjMeas {K : Type} (g : Matrix (Fin 2) (Fin 2) ℂ) (F : K → Matrix (Fin 2) (Fin 2) ℂ) :
    K → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k => g * F k * gᴴ

/-- The four-outcome measurement proportional to `{gFg† | g ∈ G}` (Claim 3):
`{gFg† / √(2 Tr(F†F))}_{g ∈ G}`, a measurement for every `F ≠ 0` since
`∑_{g∈G} g A g† = 2 Tr(A) I` on a qubit. -/
noncomputable def pauliMeas (F : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun j => (((Real.sqrt (2 * ((Fᴴ * F).trace).re))⁻¹ : ℝ) : ℂ) • (pauliG j * F * (pauliG j)ᴴ)

/-- `σ_{0,b} − σ_{1,b}` (`= Z` for `b = +`, `= X` for `b = ×`). -/
noncomputable def bb84Diff (b : Basis) : Matrix (Fin 2) (Fin 2) ℂ :=
  bb84 false b - bb84 true b

/-- **`C(F)` (p. 12).** `C(F) = ∑_b ‖r F(σ_{0,b} − σ_{1,b})F + (1 − r) Tr(F(σ_{0,b} − σ_{1,b})F) I/2‖_tr
= ∑_b ‖N_r(F(σ_{0,b} − σ_{1,b})F)‖_tr` (full trace norm). -/
noncomputable def Cval (r : ℝ) (F : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ b : Basis, WildeQIT.traceNorm (depol r (F * bb84Diff b * F))

/-- The feasible set of the one-operator problem: `F ⪰ 0` with `Tr F² = 1/2` (Eq. (B2) and the
normalization `4 Tr(FF) = 2` on p. 11). -/
def IsFeasibleF (F : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  F.PosSemidef ∧ (F * F).trace = 1 / 2

/-- `F` maximizes `C_r` over the feasible set (the reading of "the operator that maximizes
`C(F)`" in Claims 5-7: every maximizer). -/
def IsMaximizerC (r : ℝ) (F : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsFeasibleF F ∧ ∀ F', IsFeasibleF F' → Cval r F' ≤ Cval r F

end NoisyStorageOT


