-- Prove2me | Definitions.hex_d6.hex_7f.Def_DeFinettiAnyDist_Channels
-- name    : DeFinettiAnyDist_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:59.222542+00:00
-- url     : https://prove2.me/theorems/d67f2da2-4921-55a5-b7d4-85515a885ace
-- title:
--   Channels: normalized Choi state, CP order, $\Phi^{\otimes k}$, mixtures, reduced channel (59), covariance (60), no-signalling (61), Definition 2, diamond-norm bound
-- statement:
--   Channel notation of Sections 3 and 5.1 (pp. 10–12, 19–20).
--
--   * $\mathrm{CPTP}(A,B)$: completely positive, trace-preserving linear maps $\mathcal L(A)\to\mathcal L(B)$. Its measurable structure is the Borel structure of the finite-dimensional space of maps, induced by the Choi matrix.
--   * Normalized Choi state (17): $J(\Phi)=(\Phi\otimes\mathrm{id}_{A'})(|\Omega\rangle\langle\Omega|)$, $|\Omega\rangle=d_A^{-1/2}\sum_i|i\rangle|i\rangle$, written as a state on $A'B$: $J(\Phi)_{(a,b),(a',b')}=d_A^{-1}\,\Phi(|a\rangle\langle a'|)_{bb'}$.
--   * CP order: $\mathcal N\le_{\mathrm{CP}}\mathcal M$ iff $\mathcal M-\mathcal N$ is completely positive.
--   * $\Phi^{\otimes k}$ is the tensor-power map, $\Phi^{\otimes k}(|i\rangle\langle j|)=\bigotimes_t\Phi(|i_t\rangle\langle j_t|)$. A mixture $\int\mathcal E_\Phi\,d\nu(\Phi)$ of linear maps is the map $X\mapsto\int\mathcal E_\Phi(X)\,d\nu(\Phi)$, defined through the matrix units.
--   * **Reduced channel (59):** $\mathcal N^{(k)}(\rho)=\operatorname{Tr}_{B_{k+1}\cdots B_n}\mathcal N^{(n)}(\rho\otimes\tau_{A'}^{\otimes(n-k)})$, extended linearly.
--   * **Permutation covariance (60):** $\mathcal N^{(n)}(U^\pi\rho\,U^{\pi\dagger})=U^\pi\mathcal N^{(n)}(\rho)U^{\pi\dagger}$ for all $\pi\in S_n$, $\rho\in\mathcal D(A'^n)$.
--   * **No-signalling (61):** $\operatorname{Tr}_{B_n}\mathcal N^{(n)}(\rho)=\operatorname{Tr}_{B_n}\mathcal N^{(n)}(\operatorname{Tr}_{A'_n}\rho\otimes\tau_{A'_n})$ for all $\rho\in\mathcal D(A'^n)$.
--   * **Definition 2 (almost-iid channel).** $\mathcal N^{(k)}\in\mathrm{CPTP}(A^k,B^k)$ is $\binom kr$-almost-iid along $\Phi\in\mathrm{CPTP}(A,B)$ if $J(\mathcal N^{(k)})$, regarded as a state on $(A'B)^k$ by grouping $A'_i$ with $B_i$, is a $\binom kr$-almost-iid state along $J(\Phi)$.
--   * **Diamond norm:** $\|\Lambda\|_\diamond\le c$ means $\|(\Lambda\otimes\mathrm{id}_{A^k})(\rho)\|_1\le c$ for every state $\rho$ on $A^k\otimes A^k$ (no factor $\tfrac12$).
--
--   **Formalization Note** Channels are the published `MatrixMap` with the published `IsCompletelyPositive` and `IsTracePreserving`. The reduced channel traces out the last $n-k$ outputs. At $n=0$ there is no last site, and (61) holds trivially. The diamond-norm bound is stated directly as a bound for every input state, with a reference system of the input dimension; for the Hermiticity-preserving differences of channels used here this is equivalent to $\|\Lambda\|_\diamond\le c$, and it avoids the junk value of a real supremum.
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Eqs. (17)-(18), Definition 2, pp. 10-12; Eqs. (58)-(61), pp. 19-20

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder MatrixMap

namespace DeFinettiAnyDist

/-!
# Channels: Choi states, CP order, tensor powers, mixtures, reduced channels, Definition 2

arXiv:2609.40343v1, Section 3, pp. 10-12 (Eqs. (17)-(18), Definition 2) and Section 5.1,
pp. 19-20 (Eqs. (58)-(61)).

* A channel `Φ ∈ CPTP(A, B)` is a `ℂ`-linear map `Matrix A A ℂ → Matrix B B ℂ` (the published
  `MatrixMap A B ℂ`) that is completely positive and trace preserving (the published predicates
  `MatrixMap.IsCompletelyPositive`, `MatrixMap.IsTracePreserving`).
* `J(Φ) = (Φ ⊗ id_{A'})(|Ω⟩⟨Ω|)`, `|Ω⟩ = d_A^{-1/2} Σ_i |i⟩|i⟩` (Eq. (17)), written as a state on
  `A'B` (index `A × B`): `J(Φ)_{(a,b),(a',b')} = d_A^{-1} Φ(|a⟩⟨a'|)_{b b'}` (`choi`).
* `𝒩 ≤_CP ℳ` iff `ℳ - 𝒩` is completely positive (`CPLE`).
* `Φ^{⊗k}` (`chanPow`) and mixtures `∫ ℰ_Φ dν(Φ)` (`mixMap`): the mixture is the linear map
  `X ↦ Σ_{i,j} X_{ij} ∫ ℰ_Φ(|i⟩⟨j|) dν(Φ)`, equal to `X ↦ ∫ ℰ_Φ(X) dν(Φ)` under `MapIntegrable`.
* The measurable structure on `CPTP(A, B)` (`Channel A B`) is the one induced by the Choi
  matrix, i.e. the Borel structure of the finite-dimensional topology.
* The reduced channel (59), permutation covariance (60), no-signalling (61) and Definition 2.
* The diamond norm `‖Λ‖_⋄ = sup_ρ ‖(Λ ⊗ id)(ρ)‖_1` (no factor `1/2`), with reference system of the
  input dimension; it is stated through `DiamondLE`.
-/

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `Φ ∈ CPTP(A, B)`. -/
def IsChannel (Φ : MatrixMap A B ℂ) : Prop :=
  Φ.IsCompletelyPositive ∧ Φ.IsTracePreserving

/-- The normalized Choi state `J(Φ)` of Eq. (17), as an operator on `A'B` (index `(a, b)`):
`J(Φ)_{(a,b),(a',b')} = d_A^{-1} Φ(|a⟩⟨a'|)_{b b'}`. -/
noncomputable def choi (Φ : MatrixMap A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => ((Fintype.card A : ℂ)⁻¹) * Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- `CPTP(A, B)` as a type. -/
def Channel (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] :=
  {Φ : MatrixMap A B ℂ // IsChannel Φ}

/-- The measurable structure on `CPTP(A, B)` induced by the Choi matrix (an injective linear
image), i.e. the Borel structure of its finite-dimensional topology. -/
noncomputable instance instMeasurableSpaceChannel : MeasurableSpace (Channel A B) :=
  MeasurableSpace.comap (fun Φ : Channel A B => choi Φ.1) inferInstance

/-- `𝒩 ≤_CP ℳ`: `ℳ - 𝒩` is completely positive. -/
def CPLE (N M : MatrixMap A B ℂ) : Prop :=
  (M - N).IsCompletelyPositive

/-- Tensor product of matrices on the sites of `Fin k`: `(⊗_t X_t)_{i,j} = Π_t (X_t)_{i_t j_t}`. -/
def siteKron {k : ℕ} (X : Fin k → Matrix B B ℂ) : Matrix (Fin k → B) (Fin k → B) ℂ :=
  Matrix.of fun i j => ∏ t, X t (i t) (j t)

/-- The tensor-power channel `Φ^{⊗k}`, defined on matrix units by
`Φ^{⊗k}(|i⟩⟨j|) = ⊗_t Φ(|i_t⟩⟨j_t|)` and extended linearly. -/
noncomputable def chanPow (k : ℕ) (Φ : MatrixMap A B ℂ) : MatrixMap (Fin k → A) (Fin k → B) ℂ where
  toFun X := ∑ i, ∑ j, X i j • siteKron (fun t => Φ (Matrix.single (i t) (j t) 1))
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, smul_smul]

/-- The family `Φ ↦ ℰ_Φ` of maps is integrable: every `Φ ↦ ℰ_Φ(|i⟩⟨j|)` has integrable entries. -/
def MapIntegrable {A' B' : Type*} [Fintype A'] [DecidableEq A'] {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (E : Ω → MatrixMap A' B' ℂ) : Prop :=
  ∀ i j, MatIntegrable ν (fun ω => E ω (Matrix.single i j 1))

/-- The mixture `∫ ℰ_ω dν(ω)` of linear maps:
`X ↦ Σ_{i,j} X_{ij} ∫ ℰ_ω(|i⟩⟨j|) dν(ω)` (`= ∫ ℰ_ω(X) dν(ω)` when `MapIntegrable ν ℰ`). -/
noncomputable def mixMap {A' B' : Type*} [Fintype A'] [DecidableEq A'] {Ω : Type*}
    [MeasurableSpace Ω] (ν : Measure Ω) (E : Ω → MatrixMap A' B' ℂ) : MatrixMap A' B' ℂ where
  toFun X := ∑ i, ∑ j, X i j • matInt ν (fun ω => E ω (Matrix.single i j 1))
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, smul_smul]

/-- The reduced channel of Eq. (59): `𝒩^{(k)}(ρ) = Tr_{B_{k+1} ⋯ B_n} 𝒩^{(n)}(ρ ⊗ τ_{A'}^{⊗(n-k)})`
(the maximally mixed state fed into the last `n - k` inputs, the last `n - k` outputs traced out),
extended linearly. -/
noncomputable def reducedChannel {k n : ℕ} (hk : k ≤ n) (N : MatrixMap (Fin n → A) (Fin n → B) ℂ) :
    MatrixMap (Fin k → A) (Fin k → B) ℂ where
  toFun X := ptraceLast hk (N (kronSites hk X (tpow (n - k) (tau A))))
  map_add' X Y := by
    ext i j
    simp [kronSites, ptraceLast, ptraceR, Matrix.add_kronecker, Matrix.submatrix_add, map_add,
      Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [kronSites, ptraceLast, ptraceR, Matrix.smul_kronecker, Matrix.submatrix_smul, map_smul,
      Finset.mul_sum]

/-- Permutation covariance, Eq. (60): `𝒩(U^π ρ U^π†) = U^π 𝒩(ρ) U^π†` for all `π ∈ S_n` and all
`ρ ∈ 𝒟(A'^n)` (input permutation on `A'^n`, output permutation on `B^n`). -/
def IsPermCovariant {n : ℕ} (N : MatrixMap (Fin n → A) (Fin n → B) ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (ρ : Matrix (Fin n → A) (Fin n → A) ℂ), IsState ρ →
    N (permMat π * ρ * (permMat π)ᴴ) = permMat π * N ρ * (permMat π)ᴴ

/-- No-signalling, Eq. (61): `Tr_{B_n} 𝒩(ρ) = Tr_{B_n} 𝒩(Tr_{A'_n}(ρ) ⊗ τ_{A'_n})` for all
`ρ ∈ 𝒟(A'^n)`, i.e. the last input `A'_n` does not signal to `B_1 ⋯ B_{n-1}`. (At `n = 0` there
is no last site and the condition holds trivially.) -/
def IsNoSignalling {n : ℕ} (N : MatrixMap (Fin n → A) (Fin n → B) ℂ) : Prop :=
  ∀ ρ : Matrix (Fin n → A) (Fin n → A) ℂ, IsState ρ →
    ptraceLast (Nat.sub_le n 1) (N ρ) =
      ptraceLast (Nat.sub_le n 1)
        (N (kronSites (Nat.sub_le n 1) (ptraceLast (Nat.sub_le n 1) ρ) (tpow (n - (n - 1)) (tau A))))

/-- The Choi state of a channel on `k` sites, regrouped from `A'^k B^k` to `(A'B)^k`
(`A'_i` grouped with `B_i`). -/
noncomputable def choiSites {k : ℕ} (N : MatrixMap (Fin k → A) (Fin k → B) ℂ) :
    Matrix (Fin k → A × B) (Fin k → A × B) ℂ :=
  Matrix.reindex (regroup A B k).symm (regroup A B k).symm (choi N)

/-- **Definition 2** (almost-iid channel). `𝒩^{(k)} ∈ CPTP(A^k, B^k)` is `(k r)`-almost-iid along
`Φ ∈ CPTP(A, B)` if its Choi state, regarded as a state on `(A'B)^k`, is a `(k r)`-almost-iid
state along `J(Φ)`. -/
def IsAlmostIIDChannel (k r : ℕ) (Φ : MatrixMap A B ℂ) (N : MatrixMap (Fin k → A) (Fin k → B) ℂ) :
    Prop :=
  IsAlmostIID k r (choi Φ) (choiSites N)

/-- `‖Λ‖_⋄ ≤ c`: `‖(Λ ⊗ id_R)(ρ)‖_1 ≤ c` for every state `ρ` on `A ⊗ R` with `R ≅ A` (the
diamond norm, i.e. the completely bounded trace norm with no factor `1/2`; for the
Hermiticity-preserving maps used here the supremum over states with a reference of the input
dimension is the diamond norm). -/
def DiamondLE (Λ : MatrixMap A B ℂ) (c : ℝ) : Prop :=
  ∀ ρ : Matrix (A × A) (A × A) ℂ, IsState ρ →
    WHMultiplicativity.schattenNorm 1 ((Λ ⊗ₖₘ (LinearMap.id : MatrixMap A A ℂ)) ρ) ≤ c

end DeFinettiAnyDist


