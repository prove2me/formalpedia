-- Prove2me | Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
-- name    : CatalyticQEC_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:10.644793+00:00
-- url     : https://prove2.me/theorems/52e7263a-e15e-5f0f-b155-24d17b09c854
-- title:
--   Isometries, CPTP maps (Kraus form), Φ ⊗ id, ebits, U_app, Pauli-error correction, codespace, Pauli support, CQEC codes
-- statement:
--   All spaces are finite dimensional, $\mathbb C^\alpha$ for a finite type $\alpha$ of basis labels; a superoperator is a function on matrices.
--
--   - `IsIsometry V`: $V^\dagger V=1$; `conjMap V` $=\hat V:\rho\mapsto V\rho V^\dagger$ (p. 10).
--   - `krausMap K`: $\rho\mapsto\sum_iK_i\rho K_i^\dagger$; `IsKrausTP K`: $\sum_iK_i^\dagger K_i=1$; `IsCPTP Φ`: $\Phi$ has a finite Kraus representation with $\sum K_i^\dagger K_i=1$.
--   - `tensorId γ Φ` $=\Phi\otimes\mathrm{id}_\gamma$; `tensorFam`, `krausPow K m` (Kraus operators of $N^{\otimes m}$), `krausTensor K K'` (of $N\otimes N'$); `IsInstrument D`: completely positive maps with finite Kraus families summing to a trace-preserving map.
--   - `ebitVec ι` $=|\Phi\rangle^{\otimes m}$, $|\Phi\rangle=(|00\rangle+|11\rangle)/\sqrt2$, Alice's qubit $j$ paired with Bob's qubit $j$ ((17), p. 9); `ebitState` its density matrix.
--   - `appendEbits K ι` $=U_{\mathrm{app}}:|\phi\rangle\mapsto|\phi\rangle|\Phi\rangle^{\otimes c}$ (p. 11); `eaEncIso U_enc` $=(U_{\mathrm{enc}}\otimes1_B)U_{\mathrm{app}}$.
--   - `CorrectsPauliError W D u`: $D\circ(\hat N_u\otimes\mathrm{id})\circ\hat W=\mathrm{id}$ (p. 11).
--   - `codespace W` $=W(\mathbb C^K)$.
--   - `pauliCoeff A u` $=\alpha_u=2^{-n}\mathrm{Tr}(N_u^\dagger A)$, the coefficient of $A=\sum_u\alpha_uN_u$; `krausSupport A` $=\mathrm{supp}(N)=\{u:\exists i,\ \alpha_{i,u}\neq0\}$ (p. 11).
--   - `IsCQECCode N E D`: an $[[n,k;c]]$ CQEC code (p. 19, (39)): $E$ an isometry from $k$ qubits into $n$ channel qubits and $c$ catalyst qubits, $D$ CPTP, $D\circ(N\otimes\mathrm{id}^{\otimes c})\circ\hat E=\mathrm{id}^{\otimes k}$ (the printed encoder type $L^{\otimes k}\otimes L^{\otimes c}\to L^{\otimes n}$ is repaired, see the theorems using it).
--   - `IsEigenProjector A λ P`: $P$ is the orthogonal projector onto $\ker(A-\lambda)$ (Lemma 2.6).
-- source:
--   arXiv:quant-ph/0608027v2, Sec. 1.4 (p. 9), Sec. 2.1 (pp. 10-11), Sec. 4 (p. 19)

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli

/-!
# Isometries, CPTP maps, ebits and entanglement-assisted codes

Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2,
Sec. 1.4 (p. 9), Sec. 2.1 (pp. 10-11), Sec. 4 (p. 19), Sec. 5 (pp. 21-24).

All spaces are finite dimensional (`ℂ^α` for a finite type `α` of basis labels). A superoperator
`L(ℂ^α) → L(ℂ^β)` is a function on matrices; a CPTP map is one with a finite Kraus representation
`ρ ↦ Σ_i K_i ρ K_i†` with `Σ_i K_i† K_i = 1`. Identities of superoperators such as
`D ∘ N ∘ Û_enc = id^{⊗k}` are equalities of functions on all matrices.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- Superoperators `L(ℂ^α) → L(ℂ^β)`. -/
abbrev Superop (α β : Type) := Matrix α α ℂ → Matrix β β ℂ

/-- An isometry `V : ℂ^α → ℂ^β`, `V† V = 1`. -/
def IsIsometry {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (V : Matrix β α ℂ) : Prop :=
  Vᴴ * V = 1

/-- The superoperator `Û(ρ) = U ρ U†` of an operator `U` (p. 10). -/
def conjMap {α β : Type} [Fintype α] (V : Matrix β α ℂ) : Superop α β :=
  fun ρ => V * ρ * Vᴴ

/-- The map `ρ ↦ Σ_i K_i ρ K_i†` of a finite family of Kraus operators. -/
def krausMap {α β τ : Type} [Fintype α] [Fintype τ] (K : τ → Matrix β α ℂ) : Superop α β :=
  fun ρ => ∑ i, K i * ρ * (K i)ᴴ

/-- Trace preservation of a Kraus family: `Σ_i K_i† K_i = 1`. -/
def IsKrausTP {α β τ : Type} [Fintype α] [Fintype β] [Fintype τ] [DecidableEq α]
    (K : τ → Matrix β α ℂ) : Prop :=
  ∑ i, (K i)ᴴ * K i = 1

/-- A completely positive trace-preserving (CPTP) map: one with a finite Kraus representation. -/
def IsCPTP {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (Φ : Superop α β) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix β α ℂ), IsKrausTP K ∧ Φ = krausMap K

/-- `Φ ⊗ id_γ`: the superoperator `Φ` on the first register, the identity on the second
(`(Φ ⊗ id)(X ⊗ |c⟩⟨c'|) = Φ(X) ⊗ |c⟩⟨c'|`). -/
def tensorId {α β : Type} (γ : Type) (Φ : Superop α β) : Superop (α × γ) (β × γ) :=
  fun ρ p q => Φ (fun a a' => ρ (a, p.2) (a', q.2)) p.1 q.1

/-- The tensor product `⊗_j A_j` of a family of operators on blocks `j ∈ J`. -/
def tensorFam {J α β : Type} [Fintype J] (A : J → Matrix α β ℂ) : Matrix (J → α) (J → β) ℂ :=
  fun x y => ∏ j, A j (x j) (y j)

/-- Kraus operators of `N^{⊗m}` from those of `N`: `K_{s} = K_{s_1} ⊗ ⋯ ⊗ K_{s_m}` (block `j` of the
register `Fin m → α` is the `j`-th use of the channel). -/
def krausPow {α β τ : Type} (K : τ → Matrix β α ℂ) (m : ℕ) :
    (Fin m → τ) → Matrix (Fin m → β) (Fin m → α) ℂ :=
  fun s => tensorFam (fun j => K (s j))

/-- Kraus operators of `N ⊗ N'`: `K_{(i,j)} = K_i ⊗ K'_j`. -/
def krausTensor {α β α' β' τ τ' : Type} (K : τ → Matrix β α ℂ) (K' : τ' → Matrix β' α' ℂ) :
    τ × τ' → Matrix (β × β') (α × α') ℂ :=
  fun p => K p.1 ⊗ₖ K' p.2

/-- A quantum instrument `(D_m)_m`: completely positive maps, each with a finite Kraus family, whose sum
is trace preserving. -/
def IsInstrument {μ α β : Type} [Fintype μ] [Fintype α] [Fintype β] [DecidableEq α]
    (D : μ → Superop α β) : Prop :=
  ∃ (r : ℕ) (K : μ → Fin r → Matrix β α ℂ),
    (∑ m, ∑ i, (K m i)ᴴ * K m i = 1) ∧ ∀ m, D m = krausMap (K m)

/-- The state `|Φ⟩^{⊗m} = 2^{-m/2} Σ_a |a⟩_A ⊗ |a⟩_B` of `m` ebits `|Φ⟩ = (|00⟩ + |11⟩)/√2`
(Eq. (17), p. 9): Alice's qubit `j` (left) is paired with Bob's qubit `j` (right). -/
def ebitVec (ι : Type) [Fintype ι] : Bits ι × Bits ι → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt 2 : ℂ) ^ Fintype.card ι)⁻¹ else 0

/-- The density matrix `|Φ⟩⟨Φ|^{⊗m}`. -/
def ebitState (ι : Type) [Fintype ι] : Matrix (Bits ι × Bits ι) (Bits ι × Bits ι) ℂ :=
  vecMulVec (ebitVec ι) (star (ebitVec ι))

/-- `U_app |ϕ⟩ = |ϕ⟩|Φ⟩^{⊗c}` (p. 11): appends `c` ebits; the register order is
`((message, Alice's ebit halves), Bob's ebit halves)`. -/
def appendEbits (K ι : Type) [Fintype ι] [DecidableEq K] : Matrix ((K × Bits ι) × Bits ι) K ℂ :=
  fun p x => if p.1.1 = x then ebitVec ι (p.1.2, p.2) else 0

/-- The isometry `(U_enc ⊗ 1_B) U_app` of an entanglement-assisted code with encoder
`U_enc : (message) ⊗ (Alice's ebit halves) → A` (p. 11). -/
def eaEncIso {K A ι : Type} [Fintype K] [Fintype A] [Fintype ι] [DecidableEq ι] [DecidableEq K]
    (Uenc : Matrix A (K × Bits ι) ℂ) : Matrix (A × Bits ι) K ℂ :=
  (Uenc ⊗ₖ (1 : Matrix (Bits ι) (Bits ι) ℂ)) * appendEbits K ι

/-- The decoder `D` undoes the Pauli error `N_u` on Alice's register `ι` after the encoding isometry
`W : K → ℂ^{Bits ι} ⊗ ℂ^R` (`R` is untouched, e.g. Bob's ebit halves):
`D ∘ (N̂_u ⊗ id_R) ∘ Ŵ = id` (p. 11). -/
def CorrectsPauliError {K ι R : Type} [Fintype K] [Fintype ι] [Fintype R] [DecidableEq ι] [DecidableEq R]
    (W : Matrix (Bits ι × R) K ℂ) (D : Superop (Bits ι × R) K) (u : SympVec ι) : Prop :=
  ∀ ρ : Matrix K K ℂ, D (conjMap ((pauliN u ⊗ₖ (1 : Matrix R R ℂ)) * W) ρ) = ρ

/-- The codespace `W(ℂ^K)` of an encoding isometry `W`. -/
def codespace {K X : Type} [Fintype K] [DecidableEq K] (W : Matrix X K ℂ) : Submodule ℂ (X → ℂ) :=
  LinearMap.range (Matrix.toLin' W)

/-- The Pauli coefficient `α_u` of `A = Σ_u α_u N_u` (p. 11): `α_u = 2^{-n} Tr(N_u† A)` (the Pauli
matrices are an orthogonal basis, so the expansion is unique). -/
def pauliCoeff {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) (u : SympVec ι) : ℂ :=
  ((2 : ℂ) ^ Fintype.card ι)⁻¹ * trace ((pauliN u)ᴴ * A)

/-- The support `supp(N) = {u : ∃ i, α_{i,u} ≠ 0}` of a channel given by Kraus operators `A_i`
(p. 11; it depends on the Kraus representation). -/
def krausSupport {ι τ : Type} [Fintype ι] [DecidableEq ι] (A : τ → Op ι) : Set (SympVec ι) :=
  {u | ∃ i, pauliCoeff (A i) u ≠ 0}

/-- An `[[n, k; c]]` CQEC code for the channel `N` (Sec. 4, p. 19, Eq. (39); encoder type repaired to
`L^{⊗k} → L^{⊗n} ⊗ L^{⊗c}`): an isometry `E` from `k` qubits into `n` channel qubits and `c` catalyst
qubits and a CPTP `D` with `D ∘ (N ⊗ id^{⊗c}) ∘ Ê = id^{⊗k}`. -/
def IsCQECCode {n k c : ℕ} (N : Superop (Bits (Fin n)) (Bits (Fin n)))
    (E : Matrix (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k)) ℂ)
    (D : Superop (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k))) : Prop :=
  IsIsometry E ∧ IsCPTP D ∧ ∀ ρ, D (tensorId (Bits (Fin c)) N (conjMap E ρ)) = ρ

/-- `P` is the orthogonal projector onto the eigenspace `ker(A - λ)` of `A` for the value `λ`
(the projector `Π_λ` of Lemma 2.6, p. 17; `P = 0` when `λ` is not an eigenvalue). -/
def IsEigenProjector {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (lam : ℂ)
    (P : Matrix ι ι ℂ) : Prop :=
  P * P = P ∧ Pᴴ = P ∧ LinearMap.range (Matrix.toLin' P) = LinearMap.ker (Matrix.toLin' (A - lam • 1))

end CatalyticQEC


