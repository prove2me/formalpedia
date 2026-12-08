-- Prove2me | Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
-- name    : QNonlinSingle_CBNE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:10.980695+00:00
-- url     : https://prove2.me/theorems/4ef84b17-b34d-5e07-ba86-7d866f3bc7f9
-- title:
--   Collision estimators, inversion maps and the outputs of Algorithms 1, S1 and S2
-- statement:
--   - `bornProb ρ U b` $=\Pr_\rho(b|U)=\langle b|U\rho U^\dagger|b\rangle$; `cbneSetting ν ρ N_M` and `cbneLaw ν ρ N_U N_M` are the setting and data laws of the experiment with these outcome probabilities.
--   - `kSubsets N_M k`: the index sets $\{i_1<\cdots<i_k\}\subseteq\{1..N_M\}$; `AllEqualOn b S`: $b_{i_1}=\cdots=b_{i_k}$.
--   - `Mhat k b` $=\hat M^U_k=\frac{\kappa_k}{d\binom{N_M}{k}}\sum_{i_1<\cdots<i_k}\mathbb 1\{\hat b_{i_1}=\cdots=\hat b_{i_k}\}$ (1), (S11); `Gammahat O k U b` $=\hat\Gamma^U_k(O)=\frac{\kappa_{k+1}}{d\binom{N_M}{k}}\sum_{i_1<\cdots<i_k}\mathbb 1\{\hat b_{i_1}=\cdots=\hat b_{i_k}\}\langle\hat b_{i_1}|UOU^\dagger|\hat b_{i_1}\rangle$ (4), (S46).
--   - `cycWeight p π` $=\prod_{\text{cycles }c\text{ of }\pi}p_{|c|}$ (fixed points give $p_1$); `obsCycWeight o p π` for $\pi\in S_{k+1}$: the cycle through the last ($O$) slot, of length $\ell$, gives $o_{\ell-1}$, the other cycles give $p_{|c|}$. Thus $\zeta_k=\frac1{k!}\sum_\pi$ `cycWeight` at $p_j=\operatorname{tr}\rho^j$ and $\xi^O_k=\frac1{(k+1)!}\sum_\pi$ `obsCycWeight` at $o_j=\operatorname{tr}(O\rho^j)$ (the expansions (3), (6), (S9), (S45)).
--   - `invZeta ζ̂` (Step 10, (S30)): $\hat p_1=1$ and, for $k\ge2$, $\hat p_k=k\big(\hat\zeta_k-\frac1{k!}\sum_{\pi\in S_k\text{ not a }k\text{-cycle}}\prod_c\hat p_{|c|}\big)$, recursively. `invXi o₀ p̂ ξ̂` (Step 11, (S77)): $\hat o_0=o_0$ and, for $k\ge1$, $\hat o_k=(k+1)\big(\hat\xi_k-\frac1{(k+1)!}\sum_{\pi:\ \ell(\pi)<k+1}w_\pi\big)$ with $w_\pi$ = `obsCycWeight` at the already computed $\hat o_j$ ($j<k$) and $\hat p$.
--   - Algorithm outputs from data $\omega$: `zetaHat ω k` $=\hat\zeta_k=\frac1{N_U}\sum_s\hat M^{U_s}_k$; `xiHat O' ω k` $=\frac1{N_U}\sum_s\hat\Gamma^{U_s}_k(O')$; `pHat` $=\hat p_k$ (Algorithms 1, S1); `o0Hat O' ω k` $=\hat o^{(0)}_k$ = `invXi 0 p̂ (xiHat O')` for a traceless $O'$; `oHat O ω k` $=\hat o^{(0)}_k[O_0]+\operatorname{tr}(O)\hat p_k/d$ (Algorithm 1, Step 12); `oHatS2 O ω k` = `invXi (tr O) p̂ (xiHat O)` (Algorithm S2).
--   - Ancillas (Eq. (8)): `qubitKron A B` $=A\otimes B$ on $n+n_a$ qubits (system qubits first); `ancZero n_a` $=|0^{n_a}\rangle\langle0^{n_a}|$.
-- source:
--   arXiv:2605.09958v2, Eqs. (1)–(6), p. 2; Algorithm 1, p. 6; Eqs. (S9)–(S11), SM p. 3 (PDF 13); (S28)–(S30), SM pp. 6–7; Algorithm S2 and (S45)–(S46), SM p. 10 (PDF 20); (S75)–(S77), SM pp. 14–15; Eq. (8), p. 3

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment

open MeasureTheory Matrix

noncomputable section

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-! The CBNE protocol (arXiv:2605.09958v2, Eqs. (1)–(6) p. 2, Algorithm 1 p. 6,
Algorithm S1 p. 13 (SM 3), Algorithm S2 and Eq. (S45) p. 20 (SM 10)). -/

/-- Born probability `Pr_ρ(b|U) = ⟨b|UρU†|b⟩` of computational-basis outcome `b`. -/
def bornProb {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (V : U d) (b : Fin d) : ℝ :=
  (((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) b b).re

/-- Law of one CBNE setting: `U ∼ ν` and `N_M` Born-rule outcomes `b_U ∈ [d]^{N_M}`. -/
def cbneSetting {d : ℕ} (ν : Measure (U d)) (ρ : Matrix (Fin d) (Fin d) ℂ) (NM : ℕ) :
    Measure (U d × (Fin NM → Fin d)) :=
  settingLaw ν (bornProb ρ) NM

/-- Law of the CBNE data with `N_U` settings and `N_M` shots per setting. -/
def cbneLaw {d : ℕ} (ν : Measure (U d)) [SigmaFinite ν] (ρ : Matrix (Fin d) (Fin d) ℂ)
    (NU NM : ℕ) : Measure ((Fin NU → U d) × (Fin NU → Fin NM → Fin d)) :=
  experimentLaw ν (bornProb ρ) NU NM

/-- The `k`-subsets `{i₁ < ⋯ < i_k}` of the shot indices `{1, …, N_M}`. -/
def kSubsets (NM k : ℕ) : Finset (Finset (Fin NM)) :=
  (Finset.univ : Finset (Fin NM)).powersetCard k

/-- `1{b_{i₁} = ⋯ = b_{i_k}}` for the index set `S = {i₁, …, i_k}`. -/
def AllEqualOn {NM : ℕ} {X : Type*} (b : Fin NM → X) (S : Finset (Fin NM)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, b i = b j

instance {NM : ℕ} {X : Type*} [DecidableEq X] (b : Fin NM → X) (S : Finset (Fin NM)) :
    Decidable (AllEqualOn b S) := by
  unfold AllEqualOn; infer_instance

/-- The collision estimator (1)/(S11):
`M̂^U_k = κ_k / (d binom(N_M,k)) Σ_{i₁<⋯<i_k} 1{b̂_{i₁} = ⋯ = b̂_{i_k}}`. -/
def Mhat {d NM : ℕ} (k : ℕ) (b : Fin NM → Fin d) : ℝ :=
  kappa d k / ((d : ℝ) * (NM.choose k : ℝ)) *
    (((kSubsets NM k).filter (fun S => AllEqualOn b S)).card : ℝ)

/-- The estimator (4)/(S46):
`Γ̂^U_k(O) = κ_{k+1} / (d binom(N_M,k)) Σ_{i₁<⋯<i_k} 1{b̂_{i₁} = ⋯ = b̂_{i_k}} ⟨b̂_{i₁}|UOU†|b̂_{i₁}⟩`
(the common value `x` of the outcomes on the collision set is summed out; real part). -/
def Gammahat {d NM : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (V : U d)
    (b : Fin NM → Fin d) : ℝ :=
  kappa d (k + 1) / ((d : ℝ) * (NM.choose k : ℝ)) *
    ∑ S ∈ kSubsets NM k, ∑ x : Fin d,
      if (∀ i ∈ S, b i = x) then
        (((V : Matrix (Fin d) (Fin d) ℂ) * O * star (V : Matrix (Fin d) (Fin d) ℂ)) x x).re
      else 0

/-- Contribution of `π ∈ S_k` to `Σ_π tr(ρ^{⊗k} R_π)` written through the cycle type, for a
sequence `p` of moments: `Π_{cycles c of π} p_{|c|}` (fixed points contribute `p_1`). -/
def cycWeight (p : ℕ → ℝ) {k : ℕ} (π : Equiv.Perm (Fin k)) : ℝ :=
  (π.cycleType.map p).prod * p 1 ^ ((Finset.univ.filter fun x => π x = x).card)

/-- Contribution of `π ∈ S_{k+1}` to `Σ_π tr((ρ^{⊗k} ⊗ O) R_π)` through the cycle type: the
cycle through the `O` slot (the last one), of length `ℓ`, gives `o_{ℓ−1} = tr(Oρ^{ℓ−1})`, every
other cycle `c` gives `p_{|c|}` (fixed points other than the `O` slot give `p_1`). -/
def obsCycWeight (o p : ℕ → ℝ) {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) : ℝ :=
  o (Function.minimalPeriod π (Fin.last k) - 1) *
    ((π.cycleType.erase (Function.minimalPeriod π (Fin.last k))).map p).prod *
    p 1 ^ ((Finset.univ.filter fun x => π x = x ∧ x ≠ Fin.last k).card)

/-- The sequential inversion of Eq. (3)/(S9) (Step 10 of Algorithm S1, Eq. (S30)): from
estimates `ζ̂_k` it returns `p̂_1 = 1` and, for `k ≥ 2`,
`p̂_k = k (ζ̂_k − (1/k!) Σ_{π ∈ S_k not a k-cycle} Π_{cycles c} p̂_{|c|})`,
using the already computed `p̂_j`, `j < k` (every non-`k`-cycle has all cycles shorter than `k`).
The same map inverts Eq. (17) for the partial-transpose moments. -/
def invZeta (ζh : ℕ → ℝ) : ℕ → ℝ
  | k =>
    if k ≤ 1 then 1
    else
      (k : ℝ) * (ζh k - ((k.factorial : ℝ))⁻¹ *
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType ≠ {k}),
          cycWeight (fun j => if j < k then invZeta ζh j else 0) π)
termination_by k => k
decreasing_by omega

/-- The sequential inversion of Eq. (6)/(S45) (Step 11 of Algorithm 1 and of Algorithm S2,
Eq. (S77)): given `o₀ = tr(O)` (known; `0` for the traceless `O₀`), moment estimates `p̂`
(with `p̂_1 = 1`) and estimates `ξ̂_k`, it returns `ô_0 = o₀` and, for `k ≥ 1`,
`ô_k = (k+1)(ξ̂_k − (1/(k+1)!) Σ_{π ∈ S_{k+1}, the O-slot cycle shorter than k+1} w_π)`,
`w_π` the cycle-type weight `obsCycWeight` evaluated at the already computed `ô_j`, `j < k`. -/
def invXi (o0 : ℝ) (ph : ℕ → ℝ) (ξh : ℕ → ℝ) : ℕ → ℝ
  | k =>
    if k = 0 then o0
    else
      ((k : ℝ) + 1) * (ξh k - (((k + 1).factorial : ℝ))⁻¹ *
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
            (fun π : Equiv.Perm (Fin (k + 1)) => Function.minimalPeriod π (Fin.last k) ≠ k + 1),
          obsCycWeight (fun j => if j < k then invXi o0 ph ξh j else 0) ph π)
termination_by k => k
decreasing_by omega

section Algorithms

variable {d NU NM : ℕ}

/-- `ζ̂_k = (1/N_U) Σ_s M̂^{U_s}_k` (Eq. (11), Step 9). -/
def zetaHat (ω : (Fin NU → U d) × (Fin NU → Fin NM → Fin d)) (k : ℕ) : ℝ :=
  (NU : ℝ)⁻¹ * ∑ s, Mhat (d := d) k (ω.2 s)

/-- `ξ̂^{O'}_k = (1/N_U) Σ_s Γ̂^{U_s}_k(O')` (Eq. (11) with `O' = O₀`; Algorithm S2 with `O' = O`). -/
def xiHat (O' : Matrix (Fin d) (Fin d) ℂ) (ω : (Fin NU → U d) × (Fin NU → Fin NM → Fin d))
    (k : ℕ) : ℝ :=
  (NU : ℝ)⁻¹ * ∑ s, Gammahat O' k (ω.1 s) (ω.2 s)

/-- Moment estimates `p̂_k` of Algorithms 1 and S1 (Step 10; `p̂_1 = 1`). -/
def pHat (ω : (Fin NU → U d) × (Fin NU → Fin NM → Fin d)) (k : ℕ) : ℝ :=
  invZeta (zetaHat ω) k

/-- `ô^{(0)}_k` of Algorithm 1 (Step 11): inversion of (6) for the traceless observable `O'`
(`tr O' = 0`), from `ξ̂^{O'}` and `p̂`. -/
def o0Hat (O' : Matrix (Fin d) (Fin d) ℂ) (ω : (Fin NU → U d) × (Fin NU → Fin NM → Fin d))
    (k : ℕ) : ℝ :=
  invXi 0 (pHat ω) (xiHat O' ω) k

/-- Algorithm 1 output `ô_k = ô^{(0)}_k + tr(O) p̂_k / d` (Step 12), `O₀` the traceless part. -/
def oHat (O : Matrix (Fin d) (Fin d) ℂ) (ω : (Fin NU → U d) × (Fin NU → Fin NM → Fin d))
    (k : ℕ) : ℝ :=
  o0Hat (traceless O) ω k + O.trace.re * pHat ω k / (d : ℝ)

/-- Algorithm S2 output `ô_k` (Step 11): inversion of (S45) with `o₀ = tr(O)`, from `ξ̂^O`
(the full `O`) and `p̂`. -/
def oHatS2 (O : Matrix (Fin d) (Fin d) ℂ) (ω : (Fin NU → U d) × (Fin NU → Fin NM → Fin d))
    (k : ℕ) : ℝ :=
  invXi O.trace.re (pHat ω) (xiHat O ω) k

end Algorithms

/-- Index map `[2^n] × [2^{n_a}] ≃ [2^{n+n_a}]` (system qubits first, then ancillas). -/
def qubitSplit (n na : ℕ) : Fin (2 ^ n) × Fin (2 ^ na) ≃ Fin (2 ^ (n + na)) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 n na).symm)

/-- `A ⊗ B` on `n + n_a` qubits for `A` on `n` qubits and `B` on `n_a` ancilla qubits. -/
def qubitKron {n na : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B : Matrix (Fin (2 ^ na)) (Fin (2 ^ na)) ℂ) :
    Matrix (Fin (2 ^ (n + na))) (Fin (2 ^ (n + na))) ℂ :=
  Matrix.reindex (qubitSplit n na) (qubitSplit n na) (Matrix.kroneckerMap (· * ·) A B)

/-- The ancilla state `ρ_a = |0^{n_a}⟩⟨0^{n_a}|`. -/
def ancZero (na : ℕ) : Matrix (Fin (2 ^ na)) (Fin (2 ^ na)) ℂ :=
  fun i j => if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0

end QNonlinSingle


