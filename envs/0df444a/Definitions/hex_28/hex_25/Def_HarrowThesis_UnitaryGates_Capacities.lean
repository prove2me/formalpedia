-- Prove2me | Definitions.hex_28.hex_25.Def_HarrowThesis_UnitaryGates_Capacities
-- name    : HarrowThesis_UnitaryGates_Capacities
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:40:16.000688+00:00
-- url     : https://prove2.me/theorems/28252efc-e21e-51da-be86-570e2132e962
-- title:
--   The gate resource $\langle U\rangle$, $E(U)$, $\Delta E_U$, $CCE(U)$, $C^E_\to(U)$, $C^E_\leftarrow(U)$ and $\Delta\chi_U$ (§§2.2–2.3)
-- statement:
--   `gateFinRes U` is one use of a bipartite gate: a dynamic resource without test state taking Alice's $A$ and Bob's $B$ to the same systems by $\rho\mapsto U\rho U^\dagger$; `gateRes U` $=\langle U\rangle$ (p. 56, Definition 1.18). The **entanglement capacity** $E(U)$ is "the largest $E$ such that $\langle U\rangle\ge E[qq]$" (Eq. (2.6), p. 57), here the supremum in $\overline{\mathbb R}$ of $\{0\}\cup\{E>0:\langle U\rangle\ge E[qq]\}$. $\Delta E_U=\sup E((U_{AB}\otimes I_{A'B'})|\psi\rangle)-E(|\psi\rangle)$ over ancillas $A'=\{1..k_A\}$, $B'=\{1..k_B\}$ of every finite dimension and unit vectors $\psi$ (Eq. (2.8)). $(C_1,C_2,E)\in CCE(U)$ iff $\langle U\rangle\ge C_1[c\to c]+C_2[c\leftarrow c]+E[qq]$ with negative rates moved to the left as consumed resources (p. 61; `posTerm z α` is $z\alpha$ for $z>0$ and the null resource otherwise). $C^E_\to(U)=\max\{C_1:(C_1,0,-\infty)\in CCE(U)\}$ is the supremum of $\{0\}\cup\{C>0:\exists R>0,\ \langle U\rangle+R[qq]\ge C[c\to c]\}$ (unlimited entanglement $\infty[qq]$ read as some finite rate $R$), and $C^E_\leftarrow(U)$ likewise with $[c\leftarrow c]$. For an ensemble $\mathcal E=\sum_ip_i|i\rangle\langle i|^{X_A}\otimes|\psi_i\rangle\langle\psi_i|^{A_1A_2B_1B_2}$ (Eq. (2.14), $A_1=A$, $B_1=B$, finite index set, ancillas of any finite dimension), $I(X_A;B)_{\mathcal E}$ with $B=B_1B_2$ is the mutual information of $\sum_ip_i|i\rangle\langle i|\otimes\operatorname{Tr}_{A_1A_2}\psi_i$; $\Delta\chi_U=\sup_{\mathcal E}[I(X_A;B)_{U(\mathcal E)}-I(X_A;B)_{\mathcal E}]$ (Eqs. (2.15), (2.20)).
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eqs. (2.6), (2.8), pp. 56–57; pp. 60–61; Eqs. (2.14)–(2.15), (2.20), pp. 63–64

import Mathlib
import Definitions.hex_fe.hex_dd.Def_HarrowThesis_UnitaryGates_UnitRes
import Definitions.hex_f6.hex_be.Def_HarrowThesis_UnitaryGates_Schmidt

/-!
# Capacities of a bipartite unitary gate (Harrow, §§2.2–2.3)

Harrow, arXiv:quant-ph/0512255v1, Eq. (2.6) and Theorem 2.6 (p. 57), the rate regions `CC(U)`,
`CCE(U)` and the capacities `C^E_→`, `C^E_←` (pp. 60–61), ensembles (2.14)–(2.15) and
Theorem 2.9 (pp. 63–64). Capacities are suprema taken in `EReal` (no junk value on an
unbounded set); ancilla spaces `A′`, `B′` of every finite dimension `k` are `Fin k`.
-/

open scoped Matrix ComplexOrder ComplexConjugate Kronecker MatrixMap

namespace HarrowThesis.UnitaryGates

/-- The finite resource of one use of a bipartite gate `U : AB → AB` (p. 56): a proper dynamic
resource (no relative inputs, trivial test state) with Alice's input and output `A`, Bob's
input and output `B`, and operation `ρ ↦ U ρ U†`. -/
noncomputable def gateFinRes {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : FinRes where
  slot := { Aabs := A, Arel := Unit, Babs := B, Brel := Unit, Aout := A, Bout := B, ω := 1 }
  op := MatrixMap.conj U ∘ₗ MatrixMap.submatrix ℂ (fun p : A × B => ((p.1, ()), (p.2, ())))

/-- The asymptotic i.i.d. resource `⟨U⟩` of a gate (p. 56, Definition 1.18): `(U^{⊗n})_n`. -/
noncomputable def gateRes {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : AsymRes :=
  AsymRes.iid (gateFinRes U)

/-- **Entanglement capacity** `E(U)` (Eq. (2.6), p. 57): "the largest `E` such that
`⟨U⟩ ≥ E[qq]`", as the supremum in `EReal` of the achievable rates. Rate `0` (generate nothing)
is always achievable and is included; a positive rate `E` is achievable when
`⟨U⟩ ≥ E[qq]` in the sense of Definition 1.16. -/
noncomputable def entCap {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup ((fun e : ℝ => (e : EReal)) '' ({0} ∪ {e : ℝ | 0 < e ∧ (gateRes U).Ge (e • ebit)}))

/-- The one-use entanglement increase `E((U_{AB} ⊗ I_{A′B′})|ψ⟩) − E(|ψ⟩)` for
`|ψ⟩ ∈ H_{AA′BB′}` with ancillas `A′ = Fin kA`, `B′ = Fin kB`. -/
noncomputable def entIncrease {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (U : Matrix (A × B) (A × B) ℂ) {kA kB : ℕ}
    (ψ : (A × Fin kA) × (B × Fin kB) → ℂ) : ℝ :=
  entEntropy (applyGate U ψ) - entEntropy ψ

/-- `ΔE_U := sup_{|ψ⟩ ∈ H_{AA′BB′}} E((U_{AB} ⊗ I_{A′B′})|ψ⟩) − E(|ψ⟩)` (Eq. (2.8), p. 57), the
supremum ranging over ancilla spaces `A′`, `B′` of any finite dimension (`kA`, `kB`) and over
all pure states (unit vectors) `ψ`; taken in `EReal`. -/
noncomputable def deltaE {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : EReal :=
  ⨆ (kA : ℕ) (kB : ℕ) (ψ : (A × Fin kA) × (B × Fin kB) → ℂ) (_ : IsUnitVec ψ),
    ((entIncrease U ψ : ℝ) : EReal)

/-- `z[unit]` for a signed rate `z`, keeping only its positive part: `z • α` if `z > 0` and the
null resource otherwise (Definition 1.20 defines `zα` for `z > 0`). -/
noncomputable def posTerm (z : ℝ) (α : AsymRes) : AsymRes :=
  if 0 < z then z • α else AsymRes.zero

/-- `(C₁, C₂, E) ∈ CCE(U)` (p. 61): `⟨U⟩ ≥ C₁[c → c] + C₂[c ← c] + E[qq]`, where "when some of
`C₁, C₂, E` are negative, it means that the resource is being consumed": each negative term
`z[unit]` is moved to the left-hand side as `(−z)[unit]`. -/
def InCCE {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) (C₁ C₂ E : ℝ) : Prop :=
  (gateRes U + posTerm (-C₁) cbit + posTerm (-C₂) cbitBack + posTerm (-E) ebit).Ge
    (posTerm C₁ cbit + posTerm C₂ cbitBack + posTerm E ebit)

/-- **Entanglement-assisted forward classical capacity** (p. 61)
`C^E_→(U) := max{C₁ : (C₁, 0, −∞) ∈ CCE(U)}`: the supremum (in `EReal`) of the rates `C₁` with
`⟨U⟩ + ∞[qq] ≥ C₁[c → c]`, where `α + ∞β ≥ γ` means `α + Rβ ≥ γ` for some finite `R > 0`
(the entanglement consumed at a finite rate). Rate `0` is included. -/
noncomputable def capEFwd {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup ((fun c : ℝ => (c : EReal)) ''
    ({0} ∪ {c : ℝ | 0 < c ∧ ∃ R : ℝ, 0 < R ∧ (gateRes U + R • ebit).Ge (c • cbit)}))

/-- **Entanglement-assisted backward classical capacity** (p. 61)
`C^E_←(U) := max{C₂ : (0, C₂, −∞) ∈ CCE(U)}`, as `capEFwd` with `[c ← c]`. -/
noncomputable def capEBwd {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup ((fun c : ℝ => (c : EReal)) ''
    ({0} ∪ {c : ℝ | 0 < c ∧ ∃ R : ℝ, 0 < R ∧ (gateRes U + R • ebit).Ge (c • cbitBack)}))

/-- `I(X_A; B)_E` for the ensemble `E = Σ_i p_i |i⟩⟨i|^{X_A} ⊗ |ψ_i⟩⟨ψ_i|^{A₁A₂B₁B₂}` of
Eq. (2.14) (p. 63), with `A₁ = A`, `B₁ = B` (where `U` acts), ancillas `A₂ = Fin kA`,
`B₂ = Fin kB`, Alice holding `X_A A₁ A₂` and Bob `B = B₁B₂`: the mutual information of the
classical–quantum state `Σ_i p_i |i⟩⟨i| ⊗ Tr_{A₁A₂} ψ_i` on `X_A B`. -/
noncomputable def ensembleInfo {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {n kA kB : ℕ} (p : Fin n → ℝ)
    (ψ : Fin n → (A × Fin kA) × (B × Fin kB) → ℂ) : ℝ :=
  mutualInfo (cqState p (fun i => reducedSnd (ψ i)))

/-- `ΔχU := sup_E [I(X_A; B)_{U(E)} − I(X_A; B)_E]` (Eq. (2.20), p. 64), the supremum over all
ensembles `E` of the form (2.14): finitely many indices `i ∈ Fin n`, a probability vector `p`,
ancillas `A₂`, `B₂` of any finite dimension and pure states `ψ_i`; `U(E)` replaces each `ψ_i`
by `(U^{A₁B₁} ⊗ I)ψ_i` (Eq. (2.15)). Taken in `EReal`. -/
noncomputable def deltaChi {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : EReal :=
  ⨆ (n : ℕ) (kA : ℕ) (kB : ℕ) (p : Fin n → ℝ) (ψ : Fin n → (A × Fin kA) × (B × Fin kB) → ℂ)
    (_ : IsProb p ∧ ∀ i, IsUnitVec (ψ i)),
    ((ensembleInfo p (fun i => applyGate U (ψ i)) - ensembleInfo p ψ : ℝ) : EReal)

end HarrowThesis.UnitaryGates


