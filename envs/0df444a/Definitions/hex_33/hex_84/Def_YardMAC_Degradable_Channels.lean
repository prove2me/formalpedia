-- Prove2me | Definitions.hex_33.hex_84.Def_YardMAC_Degradable_Channels
-- name    : YardMAC_Degradable_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:07.523287+00:00
-- url     : https://prove2.me/theorems/3384a915-8f71-51d9-bc08-8623b52631ce
-- title:
--   Isometric extensions, complementary channels, coherent information $I_c(A\rangle B)$ and $I_c(\rho,\mathcal N)$, degradable channels and instruments
-- statement:
--   All systems are finite-dimensional; a bipartite system $XY$ is indexed by pairs $(x,y)$ and $A'^k$ by functions $\{1,\dots,k\}\to A'$. Entropies are von Neumann entropies in bits ($\log=\log_2$, $0\log0=0$).
--
--   * $|\psi\rangle\langle\psi|$ is the rank-one operator of a vector $\psi$; $\psi$ is a unit vector if $\sum_i|\psi_i|^2=1$. A probability vector is $p\ge0$ with $\sum_xp(x)=1$; $H(p)=-\sum_xp(x)\log_2p(x)$.
--   * **Coherent information of a state** (§3.4, p. 47): $I_c(A\rangle B)_\omega=-H(A|B)_\omega=H(B)-H(AB)=H(\operatorname{Tr}_A\omega)-H(\omega)$.
--   * An **isometry** $U:A'\to CE$ is a matrix with $U^\dagger U=1_{A'}$. Its channel is $\mathcal N(X)=\operatorname{Tr}_EUXU^\dagger$ and its **complementary channel** is $\mathcal N^c(X)=\operatorname{Tr}_CUXU^\dagger$ (pp. 31–34, 46).
--   * **Coherent information of a channel** (§3.4, p. 46): $I_c(\rho,\mathcal N)=H(\mathcal N(\rho))-H(\mathcal N^c(\rho))$, computed from an isometric extension $U$ of $\mathcal N$.
--   * **Degradable** (§9.2, p. 124): the channel of $U$ is degradable if there is a channel (completely positive trace-preserving map, given by a finite Kraus family) $\mathcal N^d:C\to E$ with $\mathcal N^c=\mathcal N^d\circ\mathcal N$, where $\mathcal N^c$ is the complement of the same $U$.
--   * $U_1\otimes U_2:A_1'A_2'\to(C_1C_2)(E_1E_2)$ and $U^{\otimes k}:A'^k\to C^kE^k$ are the tensor-product isometric extensions, $\langle c,e|U^{\otimes k}|a\rangle=\prod_i\langle c_i,e_i|U|a_i\rangle$.
--   * For an operator $X$ on $AA'^k$ and an input $i$, $\mathcal N_i(X)$ is the operator on $A_iC$, $A_i=AA'_1\cdots A'_{i-1}A'_{i+1}\cdots A'_k$, obtained by regrouping $AA'^k\cong A_iA'_i$ and applying $\mathrm{id}_{A_i}\otimes\mathcal N$ (p. 125).
--   * An **instrument** $\mathcal N:A'\to SB$ (§11.1, p. 139): $\mathcal N(\tau)=\sum_sp(s)|s\rangle\langle s|_S\otimes\mathcal N_s(\tau)$ for a finite set $S$.
--   * For isometric extensions $U_s:A'\to BE'$ the isometry of §11.1 is $U=\sum_s\sqrt{p(s)}\,|s\rangle_S|s\rangle_{E''}\otimes U_s:A'\to(SB)(E''E')$, i.e. $\langle(s,b),(s',e)|U|a\rangle=\delta_{ss'}\sqrt{p(s)}\langle b,e|U_s|a\rangle$.
--
--   **Formalization Note** Built on the published `IsDensityMatrix`, `traceLeft`, `traceRight`, `vnEntropy` (bits), `Superop`, `IsChannel` (finite Kraus family) and `idTensorSuperop` of the `QAlgorithms.Defs` layer. The state-form coherent information duplicates the draft `YardMAC.Supplementary.coherentInfo` of chunk 01 (drafts cannot import drafts). Channel outputs are ordered output-first, environment-second; the §11.1 extension $U_s:A'\to E'B$ of the source is written $B\times E'$.
-- source:
--   arXiv:quant-ph/0506050v1, Section 3.4 (coherent information), p. 46; Section 9.2 (degradable channels), p. 124; Section 11.1 (instruments), p. 139

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel

/-!
# Isometric extensions, complementary channels, coherent information, degradability and
# instruments (Yard, arXiv:quant-ph/0506050v1)

All systems are finite-dimensional: a system is a finite type indexing an orthonormal basis, a
bipartite system `XY` is indexed by `X × Y` (Mathlib's Kronecker convention, first factor first),
and `A′^k` is indexed by `Fin k → A′`. Entropies are in bits (`log = log₂`, `0 log 0 = 0`,
p. 38, PDF 47).

Built on the published shared layer `QAlgorithms.Defs.*`:
* `QAlgorithms.IsDensityMatrix ρ` (positive semidefinite, trace one);
* `QAlgorithms.traceLeft` / `QAlgorithms.traceRight` (partial trace over the first / second factor);
* `QAlgorithms.vnEntropy ρ = −Tr ρ log₂ ρ`;
* `QAlgorithms.Superop`, `QAlgorithms.IsChannel` (a finite normalized Kraus family, i.e. a CPTP
  map), `QAlgorithms.idTensorSuperop` (`id_R ⊗ Φ`, reference first).
-/

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms
open scoped ComplexConjugate Matrix Kronecker

section Basic

variable {ι : Type*} [Fintype ι]

/-- The rank-one operator `|ψ⟩⟨ψ|` of a vector `ψ` (a pure state when `∑ |ψ i|² = 1`). -/
def pureState (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => ψ a * conj (ψ b)

/-- `ψ` is a unit vector: `∑ᵢ |ψᵢ|² = 1`. -/
def IsUnitVector (ψ : ι → ℂ) : Prop :=
  ∑ i, ‖ψ i‖ ^ 2 = 1

/-- Coherent information of a bipartite state, §3.4, p. 47 (PDF 56):
`I_c(A⟩B)_ω = −H(A|B)_ω = H(B) − H(AB)`, `ω_B = Tr_A ω_{AB}`, entropies in bits. -/
def coherentInfo {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ω : Matrix (A × B) (A × B) ℂ) : ℝ :=
  vnEntropy (traceLeft ω) - vnEntropy ω

/-- The Shannon entropy in bits `H(p) = −∑ₓ p(x) log₂ p(x)` (`0 log 0 = 0`, as `logb 2 0 = 0`). -/
def shannonBits (p : ι → ℝ) : ℝ :=
  ∑ x, -(p x * Real.logb 2 (p x))

/-- `p` is a probability vector. -/
def IsProbVector (p : ι → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

end Basic

section Isometry

variable {A' C E : Type*} [Fintype A'] [Fintype C] [Fintype E]

/-- `U : A′ → CE` is an isometry: `U† U = 1_{A′}`. -/
def IsIsometry [DecidableEq A'] {κ : Type*} [Fintype κ] (U : Matrix κ A' ℂ) : Prop :=
  Uᴴ * U = 1

/-- The channel `N(X) = Tr_E U X U†` of an isometric extension `U : A′ → CE`
(pp. 31–34, PDF 40–43; p. 46, PDF 55). -/
def isoChannel (U : Matrix (C × E) A' ℂ) : Superop A' C :=
  fun X => traceRight (U * X * Uᴴ)

/-- The complementary channel `N^c(X) = Tr_C U X U†` of the isometric extension `U : A′ → CE`
(p. 46, PDF 55). -/
def isoComplement (U : Matrix (C × E) A' ℂ) : Superop A' E :=
  fun X => traceLeft (U * X * Uᴴ)

/-- Coherent information of a channel, §3.4, p. 46 (PDF 55): for the channel `N` with isometric
extension `U` and complement `N^c = Tr_C U(·)U†`, `I_c(ρ, N) = H(N(ρ)) − H(N^c(ρ))`
(independent of the extension chosen, as the source remarks). -/
def chanCoherentInfo [DecidableEq C] [DecidableEq E] (U : Matrix (C × E) A' ℂ)
    (ρ : Matrix A' A' ℂ) : ℝ :=
  vnEntropy (isoChannel U ρ) - vnEntropy (isoComplement U ρ)

/-- **Degradable**, §9.2, p. 124 (PDF 133): the channel `N = Tr_E U(·)U†` of the isometric
extension `U` is degradable if there is a channel `N^d : C → E` with `N^c = N^d ∘ N`, `N^c` the
complement of the same extension `U`. Equality is on every operator of `A′`. -/
def IsDegradable [DecidableEq C] (U : Matrix (C × E) A' ℂ) : Prop :=
  ∃ D : Superop C E, IsChannel D ∧ ∀ X : Matrix A' A' ℂ, isoComplement U X = D (isoChannel U X)

/-- The isometric extension `U₁ ⊗ U₂ : A′₁A′₂ → (C₁C₂)(E₁E₂)` of `N₁ ⊗ N₂` (outputs grouped
before environments): `⟨(c₁,c₂),(e₁,e₂)|U₁ ⊗ U₂|(a₁,a₂)⟩ = ⟨c₁,e₁|U₁|a₁⟩⟨c₂,e₂|U₂|a₂⟩`. -/
def tensorIso {A₁ A₂ C₁ C₂ E₁ E₂ : Type*} (U₁ : Matrix (C₁ × E₁) A₁ ℂ)
    (U₂ : Matrix (C₂ × E₂) A₂ ℂ) : Matrix ((C₁ × C₂) × (E₁ × E₂)) (A₁ × A₂) ℂ :=
  Matrix.of fun ce a => U₁ (ce.1.1, ce.2.1) a.1 * U₂ (ce.1.2, ce.2.2) a.2

/-- The isometric extension `U^{⊗k} : A′^k → C^k E^k` of `N^{⊗k}`:
`⟨c, e|U^{⊗k}|a⟩ = ∏ᵢ ⟨cᵢ, eᵢ|U|aᵢ⟩`. -/
def tensorPowIso (U : Matrix (C × E) A' ℂ) (k : ℕ) :
    Matrix ((Fin k → C) × (Fin k → E)) (Fin k → A') ℂ :=
  Matrix.of fun ce a => ∏ i, U (ce.1 i, ce.2 i) (a i)

end Isometry

section Regroup

variable {R : Type*} {A' : Type*}

/-- Regrouping `A A′^k ≅ (A A′_{≠ i}) A′_i`: the input `i` is moved last and the other `k − 1`
inputs are grouped with the reference, `A_i = A A′₁ ⋯ A′_{i−1} A′_{i+1} ⋯ A′_k` (p. 125, PDF 134). -/
def splitAt {k : ℕ} (i : Fin k) :
    R × (Fin k → A') ≃ (R × ({j : Fin k // j ≠ i} → A')) × A' :=
  (Equiv.prodCongr (Equiv.refl R)
      ((Equiv.piSplitAt i (fun _ => A')).trans (Equiv.prodComm _ _))).trans
    (Equiv.prodAssoc R _ A').symm

/-- The state `ω_i^{A_i C_i} = N_i(Ψ)`: the channel of `U` applied to the `i`-th input of the
operator `X` on `A A′^k` only, with the reference and the other inputs kept as `A_i`. -/
def actOn {C E : Type*} [Fintype A'] [Fintype C] [Fintype E] {k : ℕ} (U : Matrix (C × E) A' ℂ)
    (i : Fin k) (X : Matrix (R × (Fin k → A')) (R × (Fin k → A')) ℂ) :
    Matrix ((R × ({j : Fin k // j ≠ i} → A')) × C) ((R × ({j : Fin k // j ≠ i} → A')) × C) ℂ :=
  idTensorSuperop (isoChannel U) (Matrix.reindex (splitAt i) (splitAt i) X)

end Regroup

section Instrument

variable {A' S B : Type*} [Fintype A'] [Fintype S] [DecidableEq S] [Fintype B]

/-- An **instrument** `N : A′ → SB`, §11.1, p. 139 (PDF 148) and §3.5, p. 49 (PDF 58):
`N(τ) = ∑ₛ p(s) |s⟩⟨s|_S ⊗ N_s(τ)` for a finite label set `S`, weights `p` and maps `N_s`
(a channel when `p` is a probability vector and every `N_s` is a channel). -/
def instrument (p : S → ℝ) (N : S → Superop A' B) : Superop A' (S × B) :=
  fun τ => ∑ s, (p s : ℂ) • (Matrix.single s s (1 : ℂ) ⊗ₖ N s τ)

/-- The isometric extension of an instrument built in §11.1, p. 139 (PDF 148):
`U = ∑ₛ √p(s) |s⟩_S |s⟩_{E″} ⊗ U_s : A′ → (SB)(E″E′)` from isometric extensions
`U_s : A′ → B E′` of the `N_s`, with environment `E = E″E′`, `E″ ≅ S`:
`⟨(s,b),(s',e)|U|a⟩ = δ_{s s'} √p(s) ⟨b, e|U_s|a⟩`. -/
def instrumentIso {E' : Type*} (p : S → ℝ) (U : S → Matrix (B × E') A' ℂ) :
    Matrix ((S × B) × (S × E')) A' ℂ :=
  Matrix.of fun be a => if be.1.1 = be.2.1 then (Real.sqrt (p be.1.1) : ℂ) * U be.1.1 (be.1.2, be.2.2) a else 0

end Instrument

/-! ### Sanity checks -/

/-- The channel of an isometric extension preserves the trace of every operator. -/
example {A' C E : Type*} [Fintype A'] [DecidableEq A'] [Fintype C] [Fintype E]
    (U : Matrix (C × E) A' ℂ) (hU : IsIsometry U) (X : Matrix A' A' ℂ) :
    (isoChannel U X).trace = X.trace := by
  have h1 : (isoChannel U X).trace = (U * X * Uᴴ).trace := by
    simp [isoChannel, traceRight, Matrix.trace, Fintype.sum_prod_type]
  rw [h1, Matrix.trace_mul_cycle]
  rw [IsIsometry] at hU
  rw [hU, Matrix.one_mul]

/-- `I_c(A⟩B) = H(B) − H(AB)` unfolds as stated. -/
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ω : Matrix (A × B) (A × B) ℂ) : coherentInfo ω = vnEntropy (traceLeft ω) - vnEntropy ω :=
  rfl

/-- The regrouping keeps the reference coordinate. -/
example {R A' : Type*} {k : ℕ} (i : Fin k) (r : R) (a : Fin k → A') :
    ((splitAt i (r, a)).1.1, (splitAt i (r, a)).2) = (r, a i) := by
  simp [splitAt, Equiv.piSplitAt]

end YardMAC.Degradable


