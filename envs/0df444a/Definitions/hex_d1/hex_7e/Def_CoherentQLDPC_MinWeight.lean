-- Prove2me | Definitions.hex_d1.hex_7e.Def_CoherentQLDPC_MinWeight
-- name    : CoherentQLDPC_MinWeight
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:04.001594+00:00
-- url     : https://prove2.me/theorems/d17e6fa3-f2ce-5578-b15e-b756f05ebb6a
-- title:
--   Minimum-weight corrections and decoder, $R_s$, $\varepsilon^{\rm MW}$, $S_{B,s}$, $\mathcal C_d(B,s)$, compatible collections, $W_{\mathcal J}$, $\chi_{\rm MW}$, $\lambda_{\rm MW}$
-- statement:
--   For every valid syndrome $s$ fix a **minimum-weight correction** $C_s$: a Pauli of syndrome $s$ with the smallest weight. Set
--   $$R_s(Y)=V^\dagger C_s^\dagger\Pi_sY\Pi_sC_sV.$$
--   A **minimum-weight decoder** $R^{\rm MW}$ is a CPTP map $L(S\otimes P)\to L(A)$ with $R^{\rm MW}(|s\rangle\langle s|\otimes\Pi_sY\Pi_s)=R_s(Y)$ for all $s,Y$, so $R^{\rm MW}\circ\mathcal M=\sum_sR_s$. Its logical error on a channel $\mathcal N$ is $\varepsilon^{\rm MW}=\tfrac12\|R^{\rm MW}\circ\mathcal N-\mathrm{id}_A\|_\diamond$ (no optimization).
--
--   For a local coherent error and the check graph $\Gamma$:
--
--   1. $S_{B,s}=S_B\cup\mathrm{supp}\,C_s$;
--   2. $\mathcal J\subseteq\mathcal C_d(B,s)$ means every $K\in\mathcal J$ is a connected component of $\Gamma[S_{B,s}]$ with at least $d$ qubits;
--   3. $\mathcal J$ is **compatible** when its members are connected sets of at least $d$ qubits, pairwise disjoint and joined by no edge of $\Gamma$;
--   4. $W_{\mathcal J}=\sum_{B\subseteq\Lambda}\sum_{s\in\Sigma:\ \mathcal J\subseteq\mathcal C_d(B,s)}R_s\circ F_B\circ\mathcal E$;
--   5. $\chi_{\rm MW}=\max\{1,e\kappa\}$ with $\kappa=\ell(w-1)$, and $\lambda_{\rm MW}=2^Da^{1/(2r)}$.
--
--   **Formalization Note** The decoder is fixed only on the range of $\mathcal M$ ("extended arbitrarily", p. 15), and the corrections only up to ties; the theorems quantify over every admissible choice. $a^{1/(2r)}$ is the real power, with $0^{1/(2r)}=0$.
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, eqs. (2), (C1)–(C3), (C5), (C16), (C28), (C38), (C45), pp. 3, 15–18

import Mathlib
import Definitions.hex_cd.hex_3f.Def_CoherentQLDPC_LocalNoise

set_option autoImplicit false

open Matrix
open scoped ENNReal

/-!
# Minimum-weight decoding: corrections, decoder, logical error and the cluster objects of
# Appendix C

Han, Zhao, Xu, Wang, Liu, *Coherent error threshold for quantum LDPC codes*, arXiv:2609.20537v1:
eq. (2) (p. 3); eqs. (C1)–(C3) (p. 15); `S_{B,s}` (C5), large components `C_d(B,s)`, `C_d`,
compatible collections and `W_J` (C16) (p. 16); `λ_MW` (Lemma 17, p. 17); `χ_MW`, `ρ_MW` (C38)
(p. 18); `ε^MW_n(Φ, p)` (C45) (p. 18).

**Formalization Note.** For each valid syndrome `s` a minimum-weight Pauli correction `C_s` is
fixed: any Pauli word of syndrome `s` and minimal weight (ties: any choice; the theorems quantify
over every choice). `R_s(Y) = V†C_s†Π_s Y Π_s C_s V`. The decoder `R^MW` is any CPTP map
`L(S ⊗ P) → L(A)` that acts as `R_s` on the outputs of the measurement, i.e.
`R^MW(|s⟩⟨s| ⊗ Π_s Y Π_s) = R_s(Y)`, so `R^MW ∘ M = Σ_s R_s`; outside the range of `M` it is
arbitrary ("extended arbitrarily", p. 15), and the theorems quantify over every such extension.
`C_d` is the family of connected (nonempty) qubit sets `K` of `Γ` with `|K| ≥ d`, and
`K ∈ C_d(B, s)` means that `K` is a connected component of `Γ[S_{B,s}]` with at least `d` qubits.
-/

namespace CoherentQLDPC

attribute [local instance] Classical.propDecidable

namespace StabilizerCode

variable {n : ℕ} (C : StabilizerCode n)

/-- `Cs` is a choice of **minimum-weight corrections**: for every valid syndrome `s`, `Cs s` has
syndrome `s` and minimal weight among the Pauli words of syndrome `s` (eq. (C1)). -/
def IsMWCorrection (Cs : C.Syn → PauliWord n) : Prop :=
  ∀ s, C.syndromeOf (Cs s) = s.1 ∧ ∀ p, C.syndromeOf p = s.1 → weight (Cs s) ≤ weight p

/-- `R_s(Y) = V† C_s† Π_s Y Π_s C_s V` (eq. (C3)). -/
noncomputable def mwBlock (Cs : C.Syn → PauliWord n) (s : C.Syn) : Map (Qb n) (Lq C.k) :=
  fun Y => C.Vᴴ * (pauliOp (Cs s))ᴴ * C.proj s * Y * C.proj s * pauliOp (Cs s) * C.V

/-- `R` is a **minimum-weight decoder** for the corrections `Cs`: a CPTP map from `S ⊗ P` to `A`
with `R(|s⟩⟨s| ⊗ Π_s Y Π_s) = R_s(Y)` for every `s ∈ Σ` and every `Y`, hence `R ∘ M = Σ_s R_s`. -/
def IsMWRecovery (Cs : C.Syn → PauliWord n) (R : Map (C.Syn × Qb n) (Lq C.k)) : Prop :=
  IsCPTP R ∧ ∀ s Y, R (C.blockOp s (C.proj s * Y * C.proj s)) = C.mwBlock Cs s Y

/-- The logical error `½‖R ∘ N − id_A‖_⋄` of a fixed decoder `R` on a channel `N` (eq. (2),
eq. (C2), eq. (C45)). -/
noncomputable def decErr (R : Map (C.Syn × Qb n) (Lq C.k)) (N : Map (Lq C.k) (C.Syn × Qb n)) :
    ℝ≥0∞ :=
  dnorm (R ∘ N - id) / 2

/-- `S_{B,s} = S_B ∪ supp C_s` (eq. (C5)). -/
def suppBs {D r : ℕ} (c : Circuit n D r) (Cs : C.Syn → PauliWord n) (B : Finset (Loc c.size))
    (s : C.Syn) : Finset (Fin n) :=
  c.suppSet B ∪ pauliSupp (Cs s)

/-- `J ⊆ C_d(B, s)`: every `K ∈ J` is a connected component of `Γ[S_{B,s}]` with at least `d`
qubits. -/
def LargeComponentsContain {D r : ℕ} (c : Circuit n D r) (Cs : C.Syn → PauliWord n) (d : ℕ)
    (J : Finset (Finset (Fin n))) (B : Finset (Loc c.size)) (s : C.Syn) : Prop :=
  ∀ K ∈ J, IsComponentOf C.checkGraph (C.suppBs c Cs B s) K ∧ d ≤ K.card

/-- `J ⊆ C_d` is **compatible**: every `K ∈ J` is a connected set of at least `d` qubits of `Γ`,
and distinct members of `J` are disjoint and joined by no edge of `Γ` (p. 16). -/
def IsCompatible (d : ℕ) (J : Finset (Finset (Fin n))) : Prop :=
  (∀ K ∈ J, IsConnectedSet C.checkGraph K ∧ d ≤ K.card) ∧
    ∀ K ∈ J, ∀ K' ∈ J, K ≠ K' → Disjoint K K' ∧ ∀ x ∈ K, ∀ y ∈ K', ¬ C.checkGraph.Adj x y

/-- `W_J = Σ_{B ⊆ Λ} Σ_{s ∈ Σ : J ⊆ C_d(B, s)} R_s ∘ F_B ∘ E` (eq. (C16)). -/
noncomputable def WJ {D r : ℕ} (c : Circuit n D r) (Cs : C.Syn → PauliWord n) (η : ℝ) (d : ℕ)
    (J : Finset (Finset (Fin n))) : Map (Lq C.k) (Lq C.k) :=
  ∑ B : Finset (Loc c.size), ∑ s ∈ Finset.univ.filter (fun s => C.LargeComponentsContain c Cs d J B s),
    C.mwBlock Cs s ∘ c.FB η B ∘ C.encode

end StabilizerCode

/-- `χ_MW = max{1, eκ}`, `κ = ℓ(w − 1)` (eq. (C38)). -/
noncomputable def chiMW (w ℓ : ℕ) : ℝ := max 1 (Real.exp 1 * ((ℓ * (w - 1) : ℕ) : ℝ))

/-- `λ_MW = 2^D a^{1/(2r)}` (Lemma 17, eq. (C28)); `a^{1/(2r)}` is the real power, `0^{1/(2r)} = 0`. -/
noncomputable def lambdaMW (D r : ℕ) (a : ℝ) : ℝ := 2 ^ D * a ^ ((1 : ℝ) / (2 * r))

end CoherentQLDPC


