-- Prove2me | Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels
-- name    : WangWildeExactCost_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:09.930404+00:00
-- url     : https://prove2.me/theorems/68f37011-3b3c-5f95-98c1-2275ac40f372
-- title:
--   Maximally correlated states, $\hat\omega^\alpha$, covariant channels, erasure/depolarizing/dephasing channels, thermal/amplifier/additive-noise bosonic channels
-- statement:
--   * (Eq. (33), p. 6) $\rho^c=\sum_{i,j=0}^{d-1}c_{ij}|ii\rangle\langle jj|$; (Eq. (36)) $\hat\omega^\alpha=\alpha\Phi^2+\frac{1-\alpha}2(|00\rangle\langle00|+|11\rangle\langle11|)$; `splitModes` regroups a Fock kernel of the modes $A\sqcup B$ as a bipartite kernel.
--   * (Eqs. (112)-(113), p. 11) the qubit identity, the completely dephasing channel $|0\rangle\langle0|\rho|0\rangle\langle0|+|1\rangle\langle1|\rho|1\rangle\langle1|$ and their average.
--   * (Eq. (224), p. 21) `IsCovariant N`: a finite group $G$ with unitary representations $U$ on $A$, $V$ on $B$, $N(U_gXU_g^\dagger)=V_gN(X)V_g^\dagger$, and $\frac1{|G|}\sum_gU_gXU_g^\dagger=\operatorname{Tr}[X]\,1/|A|$.
--   * (Eq. (225)) erasure $E_p(\rho)=(1-p)\rho+p\operatorname{Tr}[\rho]|e\rangle\langle e|$ on $\mathbb C^d\to\mathbb C^{d+1}$; (Eq. (230)) depolarizing $N_{D,p}(\rho)=(1-p)\rho+\frac p{d^2-1}\sum_{(i,j)\ne(0,0)}X^iZ^j\rho(X^iZ^j)^\dagger$; (Eq. (233)) dephasing $D_q(\rho)=(1-q)\rho+qZ\rho Z$.
--   * (Eqs. (240)-(243), p. 23) single-mode channels on $\ell^2(\mathbb N)$ characterized by characteristic functions $\chi_T(z)=\operatorname{Tr}[TD(z)]$, $D(z)=e^{za^\dagger-\bar za}$: thermal $\chi_{L(T)}(z)=\chi_T(\sqrt\eta z)e^{-(1-\eta)(N_B+1/2)|z|^2}$, amplifier $\chi_{A(T)}(z)=\chi_T(\sqrt Gz)e^{-(G-1)(N_B+1/2)|z|^2}$, additive noise $\chi_{T_\xi(T)}(z)=\chi_T(z)e^{-\xi|z|^2}$.
--
--   **Formalization Note** The Gaussian channels are the predicates `IsThermalChannel η N_B G`, `IsAmplifierChannel G N_B G'`, `IsAdditiveNoiseChannel ξ G`: a channel with the stated characteristic-function action. These are the characteristic-function forms of the Heisenberg relations (240)-(242) with environment $\theta(N_B)$ (Eq. (243), $\chi_\theta(z)=e^{-(N_B+1/2)|z|^2}$) and noise $(x+ip)/\sqrt2$, $\operatorname{Var}x=\operatorname{Var}p=\xi$; such a channel exists and is unique.
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eqs. (33), (36), (112)-(113), (224)-(243), pp. 6-23

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_27.hex_8c.Def_QAlgorithms_Papers_Independent_Dependency50_P39
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels

/-!
# Example states and channels: maximally correlated states, covariant channels, erasure,
# depolarizing and dephasing channels, thermal, amplifier and additive-noise bosonic channels

X. Wang and M. M. Wilde, arXiv:1809.09592v2: Eqs. (33), (36) (pp. 5-6), Eqs. (112)-(113) (p. 11),
Eq. (224) (p. 21), Eqs. (225), (230), (233) (pp. 21-22), Eqs. (240)-(243) (p. 23).

* `splitModes X` — a Fock-space kernel of the modes `A ⊔ B` as a bipartite kernel (Eq. (42)).
* `maxCorr d c = Σ_{i,j} c_{ij} |ii⟩⟨jj|` (Eq. (33)); `omegaHat α = αΦ² + (1−α)/2 (|00⟩⟨00| +
  |11⟩⟨11|)` (Eq. (36)).
* `IsCovariant N` (Eq. (224) and the following sentence).
* `erasure d p`, `depolarizing d p`, `dephasing q`, and the qubit channels `idQubit`,
  `fullDephasing`, `halfMix` of the proof of Proposition 14.
* Single-mode bosonic channels on `ℓ²(ℕ)` (Fock basis), characterized by their action on
  characteristic functions `χ_T(z) = Tr[T D(z)]`, `D(z) = exp(z a† − z̄ a)` (published Fock matrix
  `displacementMatrix` of `Dependency50.P39`): for the Heisenberg relations (240)-(242) with the
  environment in the thermal state `θ(N_B)` of Eq. (243) (`χ_θ(z) = e^{−(N_B+1/2)|z|²}`) and
  `x, p` i.i.d. `N(0, ξ)`,
  - thermal `L_{η,N_B}`: `χ_{L(T)}(z) = χ_T(√η z) e^{−(1−η)(N_B+1/2)|z|²}`,
  - amplifier `A_{G,N_B}`: `χ_{A(T)}(z) = χ_T(√G z) e^{−(G−1)(N_B+1/2)|z|²}`,
  - additive noise `T_ξ`: `χ_{T_ξ(T)}(z) = χ_T(z) e^{−ξ|z|²}`.
-/

noncomputable section

open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel IsTraceClass)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)

namespace WangWildeExactCost

attribute [local instance] Classical.propDecidable

/-! ### States of Sec. II.B -/

/-- Eq. (33) (p. 6): the maximally correlated state `ρ^c_{AB} = Σ_{i,j=0}^{d−1} c_{ij}|ii⟩⟨jj|`. -/
def maxCorr (d : ℕ) (c : Matrix (Fin d) (Fin d) ℂ) : Op (Fin d × Fin d) :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then c p.1 q.1 else 0

/-- Eq. (36) (p. 6): `ω̂^α_{AB} = αΦ²_{AB} + (1−α)/2 (|00⟩⟨00| + |11⟩⟨11|)`. -/
def omegaHat (α : ℝ) : Op (Fin 2 × Fin 2) :=
  fun p q => (α : ℂ) * maxEnt 2 p q +
    (((1 - α) / 2 : ℝ) : ℂ) * (if p = q ∧ p.1 = p.2 then 1 else 0)

/-- A kernel on the Fock space `ℓ²(ℕ^{A ⊔ B})` of the modes `A ⊔ B`, regrouped as a bipartite
kernel on `ℓ²(ℕ^A) ⊗ ℓ²(ℕ^B)` (Alice's modes `A`, Bob's modes `B`). -/
def splitModes {A B : Type} (X : Op (A ⊕ B → ℕ)) : Op ((A → ℕ) × (B → ℕ)) :=
  fun p q => X (Sum.elim p.1 p.2) (Sum.elim q.1 q.2)

/-! ### Channels of Sec. III.C and Sec. V -/

/-- The qubit identity channel `N₁(ρ) = ρ` (Eq. (112)). -/
def idQubit : Op (Fin 2) → Op (Fin 2) := fun X => X

/-- The completely dephasing qubit channel `N₂(ρ) = |0⟩⟨0|ρ|0⟩⟨0| + |1⟩⟨1|ρ|1⟩⟨1|` (Eq. (113)). -/
def fullDephasing : Op (Fin 2) → Op (Fin 2) := fun X i j => if i = j then X i j else 0

/-- The uniform mixture `N = (N₁ + N₂)/2` of the proof of Proposition 14 (p. 11). -/
def halfMix : Op (Fin 2) → Op (Fin 2) := fun X => (1 / 2 : ℂ) • (idQubit X + fullDephasing X)

/-- Covariance (Eq. (224) and the next sentence, p. 21) of a finite-dimensional channel: for a
finite group `G` with unitary representations `U` on `A` and `V` on `B`,
`N(U_g X U_g†) = V_g N(X) V_g†` for all `g` and `X`, and the twirl is completely depolarizing,
`(1/|G|) Σ_g U_g X U_g† = Tr[X] 1/|A|`. -/
def IsCovariant {A B : Type} [Fintype A] [Fintype B] (N : Op A → Op B) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (U : G →* Matrix.unitaryGroup A ℂ)
    (V : G →* Matrix.unitaryGroup B ℂ),
    (∀ (g : G) (X : Op A), N ((U g : Matrix A A ℂ) * X * star (U g : Matrix A A ℂ)) =
      (V g : Matrix B B ℂ) * N X * star (V g : Matrix B B ℂ)) ∧
    ∀ X : Op A, ((Fintype.card G : ℂ))⁻¹ •
        ∑ g : G, (U g : Matrix A A ℂ) * X * star (U g : Matrix A A ℂ) =
      (Matrix.trace X / (Fintype.card A : ℂ)) • idOp A

/-- Eq. (225) (p. 21): the erasure channel `E_p(ρ) = (1−p)ρ + p Tr[ρ] |e⟩⟨e|` from `ℂ^d` to
`ℂ^{d+1}`; the output basis is `Option (Fin d)` with `none` the erasure flag `|e⟩`. -/
def erasure (d : ℕ) (p : ℝ) : Op (Fin d) → Op (Option (Fin d)) := fun X a b =>
  match a, b with
  | some i, some j => ((1 - p : ℝ) : ℂ) * X i j
  | none, none => (p : ℂ) * Matrix.trace X
  | _, _ => 0

/-- Generalized Pauli shift `X|k⟩ = |k + 1 mod d⟩`. -/
def pauliX (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if (a : ℕ) = ((b : ℕ) + 1) % d then 1 else 0

/-- Generalized Pauli clock `Z|k⟩ = e^{2πik/d}|k⟩`. -/
def pauliZ (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if a = b then Complex.exp (2 * Real.pi * Complex.I * (a : ℕ) / d) else 0

/-- Eq. (230) (p. 21): the qudit depolarizing channel
`N_{D,p}(ρ) = (1−p)ρ + p/(d²−1) Σ_{(i,j)≠(0,0)} X^iZ^jρ(X^iZ^j)†`. -/
def depolarizing (d : ℕ) (p : ℝ) : Op (Fin d) → Op (Fin d) := fun ρ =>
  ((1 - p : ℝ) : ℂ) • ρ + ((p / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) •
    ∑ ij ∈ (Finset.univ : Finset (Fin d × Fin d)).filter
        (fun ij => ¬((ij.1 : ℕ) = 0 ∧ (ij.2 : ℕ) = 0)),
      ((pauliX d) ^ (ij.1 : ℕ) * (pauliZ d) ^ (ij.2 : ℕ)) * ρ *
        star ((pauliX d) ^ (ij.1 : ℕ) * (pauliZ d) ^ (ij.2 : ℕ))

/-- Eq. (233) (p. 22): the qubit dephasing channel `D_q(ρ) = (1−q)ρ + qZρZ`. -/
def dephasing (q : ℝ) : Op (Fin 2) → Op (Fin 2) := fun ρ =>
  ((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (pauliZ 2 * ρ * pauliZ 2)

/-! ### Single-mode bosonic Gaussian channels (Sec. VI.B) -/

/-- Characteristic function `χ_T(z) = Tr[T D(z)] = Σ_k Σ_l ⟨k|T|l⟩⟨l|D(z)|k⟩` of a trace-class
operator on the single-mode Fock space `ℓ²(ℕ)`. -/
def charFn (T : Op ℕ) (z : ℂ) : ℂ := ∑' k, ∑' l, T k l * displacementMatrix z l k

/-- `G` is the thermal channel `L_{η,N_B}` of Eq. (240) (environment `θ(N_B)`, Eq. (243)): a
channel on `ℓ²(ℕ)` with `χ_{G(T)}(z) = χ_T(√η z) exp(−(1−η)(N_B + 1/2)|z|²)` for every trace-class
`T`. -/
def IsThermalChannel (η NB : ℝ) (G : Op ℕ → Op ℕ) : Prop :=
  IsTraceClassChannel G ∧ ∀ T : Op ℕ, IsTraceClass T → ∀ z : ℂ,
    charFn (G T) z = charFn T ((Real.sqrt η : ℂ) * z) *
      Complex.exp (-(((1 - η) * (NB + 1 / 2) * ‖z‖ ^ 2 : ℝ) : ℂ))

/-- `G` is the amplifier channel `A_{G,N_B}` of Eq. (241) (gain `g`, environment `θ(N_B)`):
`χ_{G(T)}(z) = χ_T(√g z) exp(−(g−1)(N_B + 1/2)|z|²)`. -/
def IsAmplifierChannel (g NB : ℝ) (G : Op ℕ → Op ℕ) : Prop :=
  IsTraceClassChannel G ∧ ∀ T : Op ℕ, IsTraceClass T → ∀ z : ℂ,
    charFn (G T) z = charFn T ((Real.sqrt g : ℂ) * z) *
      Complex.exp (-(((g - 1) * (NB + 1 / 2) * ‖z‖ ^ 2 : ℝ) : ℂ))

/-- `G` is the additive-noise channel `T_ξ` of Eq. (242) (`b = a + (x + ip)/√2`, `x, p`
independent centered Gaussians of variance `ξ`): `χ_{G(T)}(z) = χ_T(z) exp(−ξ|z|²)`. -/
def IsAdditiveNoiseChannel (ξ : ℝ) (G : Op ℕ → Op ℕ) : Prop :=
  IsTraceClassChannel G ∧ ∀ T : Op ℕ, IsTraceClass T → ∀ z : ℂ,
    charFn (G T) z = charFn T z * Complex.exp (-((ξ * ‖z‖ ^ 2 : ℝ) : ℂ))

example : fullDephasing (fun _ _ => 1) 0 1 = 0 := by simp [fullDephasing]

end WangWildeExactCost


