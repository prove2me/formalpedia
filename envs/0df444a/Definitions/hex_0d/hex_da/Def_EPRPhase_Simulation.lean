-- Prove2me | Definitions.hex_0d.hex_da.Def_EPRPhase_Simulation
-- name    : EPRPhase_Simulation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:07.397895+00:00
-- url     : https://prove2.me/theorems/0dda3d2c-dc0d-55f0-9bf0-cdc975544f24
-- title:
--   Simulation with error $(\eta,\epsilon)$ (Definition 2) and simulation of local terms to inverse polynomial error
-- statement:
--   Definition 2 (p. 10, from [BH14]). $(H_{\mathrm{sim}},E)$ simulates $H_{\mathrm{target}}$ (dimension $N$) with error $(\eta,\epsilon)$ if $E$ is an isometry and there is an isometry $\tilde E$ such that:
--   - the image of $\tilde E$ is an $H_{\mathrm{sim}}$-invariant subspace with no unit vector of higher energy than a unit vector orthogonal to it (the span of $N$ lowest-energy eigenvectors);
--   - $\|H_{\mathrm{target}}-\tilde E^\dagger H_{\mathrm{sim}}\tilde E\|\le\epsilon$;
--   - $\|E-\tilde E\|\le\eta$ (operator norms).
--
--   The local terms $S$ simulate the local terms $T$ to inverse polynomial error (§§2.1–2.3, pp. 10–11) if, for every weight exponent $c$ of the target and every error exponent $p$, there are $c'$ and a polynomial-time map sending each valid $T^+$-Hamiltonian $H$ on $n$ qubits to a valid $S^+$-Hamiltonian $H_{\mathrm{sim}}$ (exponent $c'$) and rationals $\lambda$, $\mu$ with $(n+1)^{-c'}\le\lambda\le(n+1)^{c'}$ and $|\mu|\le(n+1)^{c'}$ (rescaling by a polynomial factor, shift by a polynomial multiple of the identity), such that $(\lambda^{-1}(H_{\mathrm{sim}}-\mu I),E)$ simulates $H$ with error $((n+1)^{-p},(n+1)^{-p})$ for some isometry $E$. The rescaling and identity shift are the paper's (§2.3; proof of Lemma 5, p. 15).
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Definition 2, p. 10; §§2.1–2.3, pp. 10–11

import Mathlib
import Definitions.hex_e6.hex_43.Def_ContinuumCoulombHardness
import Definitions.hex_7f.hex_fa.Def_SingleInteraction_Supplement_Linalg
import Definitions.hex_27.hex_e7.Def_EPRPhase_SPlus

/-!
# Simulation (Definition 2) and simulation to inverse polynomial error

Marwaha and Sud, arXiv:2604.13026v1, Definition 2 (p. 10, from [BH14]): "Let `H_target` be a
Hamiltonian acting on a Hilbert space `ℋ` of dimension `N`. A Hamiltonian `H_sim` acting on a Hilbert
space `ℋ_sim` and an isometry `E : ℋ → ℋ_sim` are said to simulate `H_target` with error `(η, ϵ)` if
there exists an isometry `Ẽ : ℋ → ℋ_sim` such that
* The image of `Ẽ` is equal to the subspace formed by the `N` lowest energy eigenvectors of `H_sim`.
* `‖H_target − Ẽ† H_sim Ẽ‖ ≤ ϵ`.
* `‖E − Ẽ‖ ≤ η`."

and §§2.1–2.3, pp. 10–11: "the local terms `S` simulate the local terms `T`" means every
`T⁺`-Hamiltonian is simulated by an `S⁺`-Hamiltonian of polynomially larger size, with
`ϵ, η = O(1/poly(n))`, `poly(n)` terms of norm `≤ poly(n)`; "the complexity of the `{K}⁺`-Hamiltonian
problem is invariant under rescaling by a polynomial factor and under shifting by a polynomial
multiple of the identity" (§2.3; the proof of Lemma 5 divides by `2(a − b)` and drops identity
shifts, p. 15).

Conventions.
* Operators are matrices on basis states; `‖A‖ ≤ ϵ` is the operator-norm bound
  `‖A v‖ ≤ ϵ‖v‖` for all `v` (Euclidean norm). An isometry is a matrix with `E† E = 1`.
* "The subspace formed by the `N` lowest energy eigenvectors" is read as: the image `V` of `Ẽ`
  (of dimension `N`, as `Ẽ` is an isometry) is invariant under `H_sim`, and every unit vector of
  `V` has energy at most that of every unit vector of `V^⊥`. When the `N`-th and `(N+1)`-th
  eigenvalues coincide this allows any such spectral subspace.
* `SimulatesInvPoly S T`: for every weight exponent `c` of the target and every error exponent
  `p` there is a polynomial-time map sending each valid `T⁺`-Hamiltonian `H` on `n` qubits to a valid
  `S⁺`-Hamiltonian `H_sim` (weights bounded by `(n'+1)^{c'}`, `c'` depending only on `c, p`) and
  binary rationals `λ > 0`, `μ` with `(n+1)^{−c'} ≤ λ ≤ (n+1)^{c'}` and `|μ| ≤ (n+1)^{c'}` (rescaling
  by a polynomial factor and shifting by a polynomial multiple of the identity, §2.3), such that `(λ⁻¹ (H_sim − μ I), E)` simulates `H` with error
  `((n+1)^{−p}, (n+1)^{−p})` for some isometry `E`.
-/

noncomputable section

open Matrix OAI.ContinuumCoulomb OAI.ContinuumCoulomb.BinaryEncoding SingleInteraction SingleInteraction.Supplement

namespace EPRPhase

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The operator-norm bound `‖A‖ ≤ ϵ`. -/
def OpNormLE (A : Matrix κ ι ℂ) (ε : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin A v‖ ≤ ε * ‖v‖

/-- `E` is an isometry: `E† E = 1`. -/
def IsIsometry (E : Matrix κ ι ℂ) : Prop := Eᴴ * E = 1

/-- The image of `Ẽ` is a lowest-energy spectral subspace of `H_sim`: it is `H_sim`-invariant and no
unit vector in it has more energy than a unit vector orthogonal to it. -/
def IsLowEnergyImage (Hsim : Matrix κ κ ℂ) (Et : Matrix κ ι ℂ) : Prop :=
  (∀ v ∈ LinearMap.range (Matrix.toEuclideanLin Et),
      Matrix.toEuclideanLin Hsim v ∈ LinearMap.range (Matrix.toEuclideanLin Et)) ∧
    ∀ φ ∈ LinearMap.range (Matrix.toEuclideanLin Et),
      ∀ ψ ∈ (LinearMap.range (Matrix.toEuclideanLin Et))ᗮ,
        ‖φ‖ = 1 → ‖ψ‖ = 1 → energy Hsim φ ≤ energy Hsim ψ

/-- Definition 2: `(H_sim, E)` simulates `H_target` with error `(η, ϵ)`. -/
def SimulatesWithError (Hsim : Matrix κ κ ℂ) (E : Matrix κ ι ℂ) (Htarget : Matrix ι ι ℂ)
    (η ε : ℝ) : Prop :=
  IsIsometry E ∧
    ∃ Et : Matrix κ ι ℂ, IsIsometry Et ∧ IsLowEnergyImage Hsim Et ∧
      OpNormLE (Htarget - Etᴴ * Hsim * Et) ε ∧ OpNormLE (E - Et) η

/-- "The local terms `S` can simulate the local terms `T` to inverse polynomial error" (§§2.1–2.3):
a uniform polynomial-time construction, inverse-polynomial errors, polynomially bounded weights,
and a positive rescaling `λ` and identity shift `μ` (binary rationals output by the construction), both
polynomially bounded: `(n+1)^{−c'} ≤ λ ≤ (n+1)^{c'}`, `|μ| ≤ (n+1)^{c'}` (§2.3, p. 11). -/
def SimulatesInvPoly (S T : List LocalTerm) : Prop :=
  ∀ c p : ℕ, ∃ (f : HamDesc → HamDesc × (BinaryRational × BinaryRational)) (c' : ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime hamCodec.encode
      (pair hamCodec (pair binaryRationalCodec binaryRationalCodec)).encode f) ∧
    ∀ h : HamDesc, h.Valid T c →
      (f h).1.Valid S c' ∧ 0 < (f h).2.1.denominator ∧ 0 < (f h).2.2.denominator ∧
        0 < ((f h).2.1.value : ℝ) ∧
        (((h.n : ℝ) + 1) ^ c')⁻¹ ≤ ((f h).2.1.value : ℝ) ∧
        ((f h).2.1.value : ℝ) ≤ ((h.n : ℝ) + 1) ^ c' ∧
        |((f h).2.2.value : ℝ)| ≤ ((h.n : ℝ) + 1) ^ c' ∧
        ∃ E : Matrix (Fin (f h).1.n → Fin 2) (Fin h.n → Fin 2) ℂ,
          SimulatesWithError
            ((((((f h).2.1.value : ℝ))⁻¹ : ℝ) : ℂ) •
              ((f h).1.ham S - ((((f h).2.2.value : ℝ)) : ℂ) • (1 : Matrix _ _ ℂ)))
            E (h.ham T) ((((h.n : ℝ) + 1) ^ p)⁻¹) ((((h.n : ℝ) + 1) ^ p)⁻¹)

end EPRPhase


