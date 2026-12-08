-- Prove2me | Definitions.hex_b0.hex_61.Def_UntelegraphableEnc_Attacks
-- name    : UntelegraphableEnc_Attacks
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:08.882487+00:00
-- url     : https://prove2.me/theorems/b0610fb8-09b6-5334-94a4-ce1a50634098
-- title:
--   Section 6 — the explicit computational-basis attacks on Q_{r,n} and the majority-vote probability B_t(p)
-- statement:
--   * **Computational-basis measurement** $\Phi(\rho)=\sum_i|i\rangle\langle i|\rho|i\rangle\langle i|$.
--   * **§6.1 / §6.4 attack** (pp. 24, 30): for distinct $m_0,m_1\in[n]$, $\mathcal A=(\{m_0,m_1\},B,\{P^U_b\},\Phi)$ with $B=H=\mathbb C^{rn}$, $\Phi$ the computational-basis measurement, $P^U_{m_0}=\sum_{i\in G_{0,U}}|i\rangle\langle i|$ and $P^U_{m_1}=\sum_{i\in G_{1,U}}|i\rangle\langle i|$, where $G_{0,U}=\{i:\langle i|U\sigma_{m_0}U^*|i\rangle\ge\langle i|U\sigma_{m_1}U^*|i\rangle\}$ and $G_{1,U}=[rn]\setminus G_{0,U}$. For $n=2$, $m_0=0$, $m_1=1$ this is the telegraphing attack of §6.1 on the Haar encryption of a bit.
--   * **§6.3 attack** (p. 28): all $n$ messages, $\Phi$ the computational-basis measurement, $P^U_m=\sum_{i\in G_{m,U}}|i\rangle\langle i|$ with $G_{m,U}=\{i:\forall m'<m,\ \langle i|U\sigma_mU^*|i\rangle>\langle i|U\sigma_{m'}U^*|i\rangle\ \wedge\ \forall m'>m,\ \langle i|U\sigma_mU^*|i\rangle\ge\langle i|U\sigma_{m'}U^*|i\rangle\}$.
--   * **Majority vote** (display above Lemma 14, p. 27): $B_t(p)=\sum_{\ell=(t+1)/2}^t\binom t\ell p^\ell(1-p)^{t-\ell}$ for odd $t$ and $B_t(p)=\sum_{\ell=t/2+1}^t\binom t\ell p^\ell(1-p)^{t-\ell}+\frac12\binom t{t/2}(p(1-p))^{t/2}$ for even $t$.
--
--   **Formalization Note** The printed $G_{1,U}=[2r]\setminus G_{0,U}$ of §6.4 is read as $[rn]\setminus G_{0,U}$ ($[2r]$ is carried over from §6.1, where $rn=2r$). The receivers' POVM is $0$ on messages outside $M_0$. A one-copy attack acts on $H^{\otimes1}$, indexed by $\mathrm{Fin}\,1\to\mathrm{Fin}(rn)$. The paper writes $B_t(p)$ as $c_{t\to1}(\mathcal Q_{r,2}|\mathcal A^{(t)})$ for $t$ independent repetitions of the §6.1 attack, each in a uniformly random basis; that attack is not formalized, only $B_t(p)$.
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Section 6, pp. 24–30

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

/-!
# The explicit attacks of Section 6 and the majority-vote probability

Broadbent, Culf, Rochette, arXiv:2510.00903v1, Section 6, pp. 24–30.

* `compBasisMeas` — measurement in the computational basis, `Φ(ρ) = Σ_i |i⟩⟨i| ρ |i⟩⟨i|`.
* `diagWeight r n U m i = ⟨i|U σ_m U*|i⟩`.
* `pairwiseAttack r n m₀ m₁` — the one-copy telegraphing(-distinguishing) attack of §6.1 (p. 24,
  `n = 2`, `m₀ = 0`, `m₁ = 1`) and §6.4 (p. 30): measure in the computational basis and guess `m₀`
  iff `⟨i|Uσ_{m₀}U*|i⟩ ≥ ⟨i|Uσ_{m₁}U*|i⟩`, i.e. `P^U_{m₀} = Σ_{i ∈ G_{0,U}} |i⟩⟨i|`,
  `P^U_{m₁} = Σ_{i ∉ G_{0,U}} |i⟩⟨i|` with `G_{0,U} = {i | ⟨i|Uσ_{m₀}U*|i⟩ ≥ ⟨i|Uσ_{m₁}U*|i⟩}`.
* `argmaxAttack r n` — the telegraphing attack of §6.3 (p. 28) on `Q_{r,n}`: measure in the
  computational basis and guess the smallest `m` maximising `⟨i|Uσ_mU*|i⟩`
  (`G_{m,U} = {i | ∀ m' < m, ⟨i|Uσ_mU*|i⟩ > ⟨i|Uσ_{m'}U*|i⟩ ∧ ∀ m' > m, ⟨i|Uσ_mU*|i⟩ ≥ ⟨i|Uσ_{m'}U*|i⟩}`).
* `majorityWin t p` — the winning probability of a majority vote over `t` independent rounds each
  won with probability `p`, ties broken uniformly at random (display above Lemma 14, p. 27).

**Formalization Note.** A one-copy attack with one receiver acts on `H^{⊗1}`, indexed by
`Fin 1 → Fin (r*n)`; the single receiver's space is `B = H = ℂ^{rn}` (indexed by `Fin (r*n)`), so
the joint receivers' space `B_0` is again indexed by `Fin 1 → Fin (r*n)`; the computational basis of
`B` is `{|i⟩}`. The printed set
`G_{1,U} = [2r] ∖ G_{0,U}` on p. 30 is read as `[rn] ∖ G_{0,U}` (for `n > 2` the computational basis of
`ℂ^{rn}` has `rn` elements; `[2r]` is carried over from §6.1 where `rn = 2r`).
-/

open Matrix MeasureTheory

namespace UntelegraphableEnc

/-- **Measurement in the computational basis**, `Φ(ρ) = Σ_i |i⟩⟨i| ρ |i⟩⟨i|`: the linear map keeping
the diagonal of `ρ`. -/
def compBasisMeas (X : Type*) [Fintype X] [DecidableEq X] : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun ρ := Matrix.diagonal fun i => ρ i i
  map_add' ρ σ := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c ρ := by ext i j; by_cases h : i = j <;> simp [h]

/-- `⟨i| U σ_m U* |i⟩` (a real number) for the Haar-measure encryption `Q_{r,n}`. -/
noncomputable def diagWeight (r n : ℕ) (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) (m : Fin n)
    (i : Fin (r * n)) : ℝ :=
  (((haarQECM r n).σ U m) i i).re

/-- The diagonal projector `Σ_{i ∈ G} |i⟩⟨i|` onto the computational basis vectors with index in
`G`, on `B = ℂ^D`. -/
noncomputable def diagProj {D : ℕ} (G : Fin D → Prop) [DecidablePred G] :
    Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun i => if G i then 1 else 0

open Classical in
/-- The receiver's POVM of the one-copy distinguishing attack of §6.1/§6.4 (pp. 24, 30):
`P^U_{m₀} = Σ_{i ∈ G_{0,U}} |i⟩⟨i|`, `P^U_{m₁} = Σ_{i ∈ [rn] ∖ G_{0,U}} |i⟩⟨i|` with
`G_{0,U} = {i | ⟨i|Uσ_{m₀}U*|i⟩ ≥ ⟨i|Uσ_{m₁}U*|i⟩}`; every other message gets `0`. -/
noncomputable def pairwisePOVM (r n : ℕ) (m₀ m₁ : Fin n) (U : Matrix.unitaryGroup (Fin (r * n)) ℂ)
    (m : Fin n) : Matrix (Fin (r * n)) (Fin (r * n)) ℂ :=
  if m = m₀ then diagProj (fun i => diagWeight r n U m₁ i ≤ diagWeight r n U m₀ i)
  else if m = m₁ then diagProj (fun i => ¬ diagWeight r n U m₁ i ≤ diagWeight r n U m₀ i)
  else 0

/-- The **one-copy telegraphing-distinguishing attack** `A = ({m₀, m₁}, B, {P^U_b}, Φ)` against
`Q_{r,n}` of §6.4 (p. 30), with `B = H = ℂ^{rn}` and `Φ` the computational-basis measurement; for
`n = 2`, `m₀ = 0`, `m₁ = 1` it is the telegraphing attack on the Haar encryption of a bit of §6.1
(p. 24). -/
noncomputable def pairwiseAttack (r n : ℕ) (m₀ m₁ : Fin n) : AttackData (haarQECM r n) 1 1 where
  b := fun _ => r * n
  M0 := {m₀, m₁}
  P := fun _ U m => pairwisePOVM r n m₀ m₁ U m
  Φ := compBasisMeas (Fin 1 → Fin (r * n))

open Classical in
/-- The receiver's POVM of the telegraphing attack of §6.3 (p. 28): `P^U_m = Σ_{i ∈ G_{m,U}} |i⟩⟨i|`
with `G_{m,U} = {i | ∀ m' < m, ⟨i|Uσ_mU*|i⟩ > ⟨i|Uσ_{m'}U*|i⟩ ∧ ∀ m' > m, ⟨i|Uσ_mU*|i⟩ ≥ ⟨i|Uσ_{m'}U*|i⟩}`
(guess the smallest maximiser). -/
noncomputable def argmaxPOVM (r n : ℕ) (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) (m : Fin n) :
    Matrix (Fin (r * n)) (Fin (r * n)) ℂ :=
  diagProj fun i => (∀ m' : Fin n, m' < m → diagWeight r n U m' i < diagWeight r n U m i) ∧
    (∀ m' : Fin n, m < m' → diagWeight r n U m' i ≤ diagWeight r n U m i)

/-- The **telegraphing attack** `A = (B, {P^U_m}, Φ)` against `Q_{r,n}` of §6.3 (p. 28), all `n`
messages, `B = H = ℂ^{rn}`, `Φ` the computational-basis measurement. -/
noncomputable def argmaxAttack (r n : ℕ) : AttackData (haarQECM r n) 1 1 where
  b := fun _ => r * n
  M0 := Finset.univ
  P := fun _ U m => argmaxPOVM r n U m
  Φ := compBasisMeas (Fin 1 → Fin (r * n))

/-- The **majority-vote winning probability** `B_t(p)` displayed above Lemma 14 (p. 27): with `t`
independent rounds each won with probability `p`,
`Σ_{ℓ=(t+1)/2}^{t} C(t,ℓ) p^ℓ (1-p)^{t-ℓ}` for odd `t` and
`Σ_{ℓ=t/2+1}^{t} C(t,ℓ) p^ℓ (1-p)^{t-ℓ} + ½ C(t,t/2) (p(1-p))^{t/2}` for even `t`. -/
noncomputable def majorityWin (t : ℕ) (p : ℝ) : ℝ :=
  if Odd t then
    ∑ l ∈ Finset.Icc ((t + 1) / 2) t, (t.choose l : ℝ) * p ^ l * (1 - p) ^ (t - l)
  else
    ∑ l ∈ Finset.Icc (t / 2 + 1) t, (t.choose l : ℝ) * p ^ l * (1 - p) ^ (t - l) +
      (1 / 2 : ℝ) * (t.choose (t / 2) : ℝ) * (p * (1 - p)) ^ (t / 2)

end UntelegraphableEnc


