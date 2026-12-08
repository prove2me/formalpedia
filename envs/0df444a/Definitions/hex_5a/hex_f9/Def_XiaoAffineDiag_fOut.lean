-- Prove2me | Definitions.hex_5a.hex_f9.Def_XiaoAffineDiag_fOut
-- name    : XiaoAffineDiag_fOut
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:32.780144+00:00
-- url     : https://prove2.me/theorems/5af95331-343f-5bdf-8b16-2a31681fc4dc
-- title:
--   Logical-fidelity and observable settings: $F_{\rm out}$ (Eq. (7)), $\langle O\rangle_{\rm out}$ (Eq. (8)) and their oracles
-- statement:
--   All data and ancilla qubits form one system of $n$ qubits. $U$ is a circuit, $p$ a law on fault configurations, and $|\psi\rangle$ (or $|\Omega\rangle$) the ideal input.
--
--   **Fidelity (Eq. (7)).** The measured commuting Hermitian checks $M_1,\dots,M_m$ include the virtual checks, and the generated subgroup $\mathcal M$ may be incomplete. A **decoder** $\mathbf s\mapsto P_{\mathbf s}$ (Pauli) is a recovery when $P_{\mathbf s}\Pi^{\rm out}_{\mathbf s,\mathcal M}=\Pi^{\rm out}_{0,\mathcal M}P_{\mathbf s}$ on every nonempty syndrome sector. An acceptance rule $A\subseteq\mathbb Z_2^m$ is the postselection, and $A=\mathbb Z_2^m$ means no postselection. Then
--   $$F_{\rm out}=\sum_ep_e\sum_{\mathbf s\in A}\big|\langle\phi|P_{\mathbf s}\Pi^{\rm out}_{\mathbf s,\mathcal M}U_e|\psi\rangle\big|^2,\qquad|\phi\rangle=U|\psi\rangle.$$
--   This is the accepted, unnormalized fidelity, and it is Eq. (7) when $A=\mathbb Z_2^m$.
--
--   **Observables (Eq. (8)).** The setting has a complete syndrome. The checks generate the output reference group, so $\Pi^{\rm out}_0=\Pi_{0}$, and $\Pi^{\rm in}_0=\prod_j(I+G_j)/2$ for the input generators $G_j$. Pauli corrections satisfy $Q_{\mathbf s}\Pi_{\mathbf s}Q_{\mathbf s}^\dagger=\Pi_0$. The corrected expectation is $\langle O\rangle_{\rm out}=\sum_ep_e\sum_{\mathbf s}\operatorname{Tr}(OQ_{\mathbf s}\Pi_{\mathbf s}\rho_e\Pi_{\mathbf s}Q_{\mathbf s}^\dagger)$. The right side of Eq. (8) is $\sum_{e,\mathbf s}p_e\langle\Omega|C_e^\dagger C_{\mathbf s}^\dagger\Pi^{\rm in}_0O^{\rm in}\Pi^{\rm in}_0C_{\mathbf s}C_e|\Omega\rangle$ with $C_e=U^\dagger U_e$, $C_{\mathbf s}=U^\dagger Q_{\mathbf s}U$ and $O^{\rm in}=U^\dagger OU$. The noisy-output expectation is $\sum_ep_e\operatorname{Tr}(O\rho_e)$.
--
--   **Postselection (Eq. (S39)).** For an acceptance rule $A$ in the observable setting, the accepted part is $\sum_ep_e\sum_{\mathbf s\in A}\operatorname{Tr}(OQ_{\mathbf s}\Pi_{\mathbf s}\rho_e\Pi_{\mathbf s}Q_{\mathbf s}^\dagger)=\sum_ep_e\sum_{\mathbf s\in A}q_e(\mathbf s)\langle O\rangle_{e,\mathbf s}$ and the acceptance probability is $\sum_ep_e\sum_{\mathbf s\in A}\Pr(\mathbf s|e)$. Their ratio is the postselected expectation $\langle O\rangle_{\rm acc}$ of Eq. (S39).
--
--   **Oracles.** Oracle 0 is the noise sampler: an encoded sample of $p$, whatever the query. Oracle 1 is the decoder $\mathbf s\mapsto P_{\mathbf s}$ (or $\mathbf s\mapsto Q_{\mathbf s}$). Oracle 2 is the postselection rule, answering $[1]$ if $\mathbf s\in A$ and $[0]$ otherwise.
--
--   **Formalization Note** The recovery relation is required only on nonempty sectors. With dependent checks (a stabilizer measured twice, say) some sectors are empty, and no Pauli maps an empty sector onto the nonempty $+1$ sector. Those syndromes never occur and contribute $0$ to $F_{\rm out}$.
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, pp. 3-4, Eqs. (6)-(8); Section S4.1-S4.2, Eqs. (S33)-(S39), SM pp. 7-9 (PDF pp. 14-16); p. 2

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat
import Definitions.hex_b6.hex_41.Def_XiaoAffineDiag_RAM
import Definitions.hex_49.hex_61.Def_XiaoAffineDiag_encodings

/-!
# The logical-fidelity and observable-expectation settings (Eqs. (6)–(8)), and their oracles

arXiv:2610.03605v1, pp. 3–4, Eqs. (6)–(8); Section S4.1–S4.2, Eqs. (S33)–(S39), SM pp. 7–9
(PDF pp. 14–16); main result 3, p. 2.

All data and ancilla qubits form one system of `n` qubits; `U` is a circuit, `p` a law on fault
configurations (circuit-level stochastic Pauli noise), `|ψ⟩` (or `|Ω⟩`) the ideal input.

* **Fidelity (Eq. (7)).** Measured commuting Hermitian checks `M_1, …, M_m` (virtual checks
  included; the generated subgroup `𝓜` may be incomplete), a decoder `s ↦ P_s` with
  `P_s Π_{s,𝓜} = Π_{0,𝓜} P_s` on every nonempty syndrome sector, and an acceptance rule `A ⊆ ℤ₂^m` (`A = ℤ₂^m`: no postselection):
  `F_out = Σ_e p_e Σ_{s ∈ A} |⟨ϕ| P_s Π_{s,𝓜} U_e |ψ⟩|²`, `|ϕ⟩ = U|ψ⟩`.
* **Observables (Eq. (8)).** Checks generating the whole output reference group (complete
  syndrome), `Π^out_0 = Π_0`, input reference projector `Π^in_0 = ∏_j (I + G_j)/2` of the input
  generators `G_j`, Pauli corrections with `Q_s Π_s Q_s† = Π_0`. The corrected expectation
  `⟨O⟩_out = Σ_e p_e Σ_s Tr(O Q_s Π_s ρ_e Π_s Q_s†)` and the right side of Eq. (8),
  `Σ_{e,s} p_e ⟨Ω|C_e† C_s† Π^in_0 O^in Π^in_0 C_s C_e|Ω⟩` with `C_e = U† U_e`, `C_s = U† Q_s U`,
  `O^in = U† O U`; the noisy-output expectation `Σ_e p_e Tr(O ρ_e)`.
* **Postselection (Eq. (S39)).** For an acceptance rule `A`, the accepted part
  `Σ_e p_e Σ_{s∈A} Tr(O Q_s Π_s ρ_e Π_s Q_s†)` and the acceptance probability
  `Σ_e p_e Σ_{s∈A} Pr(s|e)`; their ratio is the postselected expectation `⟨O⟩_acc`.
* **Oracles.** Oracle `0` is the noise sampler (an encoded sample of `p`, whatever the query);
  oracle `1` the decoder (`s ↦ P_s` or `s ↦ Q_s`); oracle `2` the postselection rule
  (`s ↦ [1]` if `s ∈ A`, else `[0]`).
-/

open Matrix

namespace XiaoAffineDiag

/-- The recovery relation `P_s Π_{s,𝓜} = Π_{0,𝓜} P_s` for every syndrome `s` whose sector is
nonempty (`Π_{s,𝓜} ≠ 0`). For dependent checks (a stabilizer measured twice, say) some sectors are
empty, no Pauli maps an empty sector onto the nonempty `+1` sector, and those syndromes never
occur; the relation is required where it can hold. -/
def IsRecovery {n m : ℕ} (M : Fin m → PauliString n) (dec : (Fin m → ZMod 2) → PauliString n) :
    Prop :=
  ∀ s, syndProj M s ≠ 0 → pauliMat (dec s) * syndProj M s = syndProj M 0 * pauliMat (dec s)

/-- The correction relation `Q_s Π_s Q_s† = Π_0` for every syndrome `s` (Eq. (8) setting). -/
def IsCorrection {n m : ℕ} (M : Fin m → PauliString n) (Q : (Fin m → ZMod 2) → PauliString n) :
    Prop :=
  ∀ s, pauliMat (Q s) * syndProj M s * (pauliMat (Q s))ᴴ = syndProj M 0

/-- The recovered (unnormalized, accepted) output fidelity
`F_out = Σ_e p_e Σ_{s ∈ A} |⟨ϕ|P_s Π_{s,𝓜} U_e|ψ⟩|²` (Eq. (7); `A = ℤ₂^m` gives Eq. (7) itself). -/
noncomputable def fOut {n m : ℕ} (C : Circuit n) (p : PMF (FaultConfig n C.length)) (ψ : Vec n)
    (M : Fin m → PauliString n) (dec : (Fin m → ZMod 2) → PauliString n)
    (acc : (Fin m → ZMod 2) → Bool) : ℝ :=
  ∑ e, (p e).toReal * ∑ s, if acc s then
    Complex.normSq (braket (idealOut C ψ) (pauliMat (dec s) * syndProj M s * noisyMat C e) ψ)
    else 0

/-- The input reference projector `Π^in_0 = ∏_j (I + G_j)/2` of input generators `G_j`. -/
noncomputable def refProj {n k : ℕ} (G : Fin k → PauliString n) : Op n := syndProj G 0

/-- The corrected expectation `⟨O⟩_out = Σ_e p_e Σ_s Tr(O Q_s Π_s ρ_e Π_s Q_s†)`. -/
noncomputable def correctedObs {n m : ℕ} (C : Circuit n) (p : PMF (FaultConfig n C.length))
    (Ω : Vec n) (M : Fin m → PauliString n) (Q : (Fin m → ZMod 2) → PauliString n) (O : Op n) : ℂ :=
  ∑ e, ((p e).toReal : ℂ) * ∑ s,
    expect ((pauliMat (Q s) * syndProj M s)ᴴ * O * (pauliMat (Q s) * syndProj M s))
      (noisyOut C e Ω)

/-- The right-hand side of Eq. (8):
`Σ_{e,s} p_e ⟨Ω|C_e† C_s† Π^in_0 O^in Π^in_0 C_s C_e|Ω⟩`, `C_e = U†U_e`, `C_s = U†Q_sU`, `O^in = U†OU`
(the sum over all `s ∈ ℤ₂^m`). -/
noncomputable def eq8 {n m k : ℕ} (C : Circuit n) (p : PMF (FaultConfig n C.length)) (Ω : Vec n)
    (G : Fin k → PauliString n)
    (Q : (Fin m → ZMod 2) → PauliString n) (O : Op n) : ℂ :=
  ∑ e, ((p e).toReal : ℂ) * ∑ s,
    braket (((circuitMat C)ᴴ * pauliMat (Q s) * circuitMat C * ((circuitMat C)ᴴ * noisyMat C e))
        *ᵥ Ω)
      (refProj G * mIni C O * refProj G)
      (((circuitMat C)ᴴ * pauliMat (Q s) * circuitMat C * ((circuitMat C)ᴴ * noisyMat C e)) *ᵥ Ω)

/-- The accepted part of the corrected expectation under postselection on `A`:
`Σ_e p_e Σ_{s ∈ A} Tr(O Q_s Π_s ρ_e Π_s Q_s†) = Σ_e p_e Σ_{s ∈ A} q_e(s) ⟨O⟩_{e,s}`, the numerator of
Eq. (S39). -/
noncomputable def acceptedObs {n m : ℕ} (C : Circuit n) (p : PMF (FaultConfig n C.length))
    (Ω : Vec n) (M : Fin m → PauliString n) (Q : (Fin m → ZMod 2) → PauliString n)
    (acc : (Fin m → ZMod 2) → Bool) (O : Op n) : ℂ :=
  ∑ e, ((p e).toReal : ℂ) * ∑ s, if acc s then
    expect ((pauliMat (Q s) * syndProj M s)ᴴ * O * (pauliMat (Q s) * syndProj M s))
      (noisyOut C e Ω) else 0

/-- The acceptance probability `Σ_e p_e Σ_{s ∈ A} q_e(s)`, the denominator of Eq. (S39). -/
noncomputable def acceptProb {n m : ℕ} (C : Circuit n) (p : PMF (FaultConfig n C.length))
    (Ω : Vec n) (M : Fin m → PauliString n) (acc : (Fin m → ZMod 2) → Bool) : ℝ :=
  ∑ e, (p e).toReal * ∑ s, if acc s then syndProb C e Ω M s else 0

/-- The noisy-output expectation `Σ_e p_e Tr(O ρ_e)` (no syndrome projection or recovery). -/
noncomputable def noisyObs {n : ℕ} (C : Circuit n) (p : PMF (FaultConfig n C.length)) (Ω : Vec n)
    (O : Op n) : ℂ :=
  ∑ e, ((p e).toReal : ℂ) * noisyExpect C e Ω O

/-- Oracles of the fidelity estimator: `0` noise sampler, `1` decoder `s ↦ P_s`, `2` postselection. -/
noncomputable def fidOracles {n m T : ℕ} (p : PMF (FaultConfig n T))
    (dec : (Fin m → ZMod 2) → PauliString n) (acc : (Fin m → ZMod 2) → Bool) : Oracles :=
  fun o l =>
    if o = 0 then p.map encFault
    else if o = 1 then PMF.pure (encPauli (dec (decBits m l)))
    else if o = 2 then PMF.pure [if acc (decBits m l) then 1 else 0]
    else PMF.pure []

/-- Oracles of the observable estimators: `0` noise sampler, `1` correction `s ↦ Q_s`. -/
noncomputable def obsOracles {n m T : ℕ} (p : PMF (FaultConfig n T))
    (Q : (Fin m → ZMod 2) → PauliString n) : Oracles :=
  fun o l =>
    if o = 0 then p.map encFault
    else if o = 1 then PMF.pure (encPauli (Q (decBits m l)))
    else PMF.pure []

/-- Oracles of the postselected observable estimator: `0` noise sampler, `1` correction `s ↦ Q_s`,
`2` postselection rule (`s ↦ [1]` if `s ∈ A`, else `[0]`). -/
noncomputable def obsAccOracles {n m T : ℕ} (p : PMF (FaultConfig n T))
    (Q : (Fin m → ZMod 2) → PauliString n) (acc : (Fin m → ZMod 2) → Bool) : Oracles :=
  fun o l =>
    if o = 0 then p.map encFault
    else if o = 1 then PMF.pure (encPauli (Q (decBits m l)))
    else if o = 2 then PMF.pure [if acc (decBits m l) then 1 else 0]
    else PMF.pure []

/-- The noise sampler alone (oracle `0`), for the noisy-output estimator. -/
noncomputable def noiseOracles {n T : ℕ} (p : PMF (FaultConfig n T)) : Oracles :=
  fun o _ => if o = 0 then p.map encFault else PMF.pure []

/-- Input of the noisy-output estimator: `n`, the circuit, a tableau of `|Ω⟩`, the observable. -/
def noisyInput {n : ℕ} (C : Circuit n) (S : Fin n → PauliString n) (o : XD2Form n) : List ℤ :=
  [(n : ℤ)] ++ encCircuit C ++ encPaulis S ++ encXD2 o

/-- Input of the fidelity estimator: `n`, the circuit, a tableau of `|ψ⟩`, the checks. -/
def fidInput {n m : ℕ} (C : Circuit n) (S : Fin n → PauliString n) (M : Fin m → PauliString n) :
    List ℤ :=
  [(n : ℤ)] ++ encCircuit C ++ encPaulis S ++ encPaulis M

/-- Input of the observable estimators: `n`, the circuit, a tableau of `|Ω⟩`, the input reference
generators, the checks, and the observable in normal form (S41). -/
def obsInput {n m k : ℕ} (C : Circuit n) (S : Fin n → PauliString n) (G : Fin k → PauliString n)
    (M : Fin m → PauliString n) (o : XD2Form n) : List ℤ :=
  [(n : ℤ)] ++ encCircuit C ++ encPaulis S ++ encPaulis G ++ encPaulis M ++ encXD2 o

end XiaoAffineDiag


