-- Prove2me | Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator
-- name    : BrickworkShadows_FrameOperator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:30.479042+00:00
-- url     : https://prove2.me/theorems/9918b473-b360-5fd3-b64c-cff5a11c3a87
-- title:
--   Frame operator $S$, Pauli matrix elements $(u|S|v)$, the estimator, its second moment and variance
-- statement:
--   For a random unitary $U$ (a map into $N$-qubit operators with an expectation functional $\mathbb E_U$) and effects $E_{i,U}=U|i\rangle\langle i|U^\dagger$, the frame operator is $S(A)=\sum_i\mathbb E_U\,(E_{i,U}|A)\,E_{i,U}$ (Eq. (5)) and its matrix element in the normalized Pauli basis $|v)=W(v)/\sqrt d$ is $(u|S|v)=\frac1d(W(u)|S(W(v)))$. For brickwork circuits $\mathbb E_U$ is the integral over independent bricks drawn from $\nu$; `bwFrameElem ν β M u v` $=(u|S_\beta|v)$. The estimator of $W(v)$ is $f(i,U)=(W(v)|E_{i,U})/(v|S|v)$ (Eq. (7)), its second moment $M_2(v,\rho)=\sum_i\mathbb E_U f(i,U)^2(E_{i,U}|\rho)$ and its variance $\sigma^2_{BW}(v,\rho)=M_2(v,\rho)-(W(v)|\rho)^2$ (Eq. (12)).
--
--   **Formalization Note** Orientation (declared reading): Eq. (5) prints $E_{i,U}=U^\dagger|i\rangle\langle i|U$, but the paper evaluates the matrix elements in Eq. (17) as $\mathrm{Tr}[W(u)^\dagger U|i\rangle\langle i|U^\dagger]$ with $U=DU_2D^\dagger U_1$; the effects here follow Eq. (17), so the second (shifted) layer twirls the observable. Values are complex numbers; the theorems state them as real numbers. The integrands are polynomials in the gate entries, so the integrals carry no integrability default.
-- source:
--   arXiv:2211.09835v2, Sec. 2.2, Eq. (5), p. 3; Eq. (7), p. 4; Eq. (12), p. 6; Eq. (17), p. 8

import Mathlib
import Definitions.hex_0b.hex_40.Def_BrickworkShadows_Pauli
import Definitions.hex_21.hex_9d.Def_BrickworkShadows_Circuit

/-!
# Frame operator, its Pauli matrix elements, the estimator, second moment and variance

Arienzo, Heinrich, Roth, Kliesch, arXiv:2211.09835v2, Sec. 2.2, p. 3, Eq. (5); p. 4, Eq. (7);
p. 6, Eq. (12); proof of Lemma 3, p. 8, Eq. (17).

For a random unitary `U` (a map `U : Ω → Op N` together with an expectation functional `E` on
`Ω`), with effects `E_{i,U} = U|i⟩⟨i|U†`:
* `frameOpE E U A = Σ_i E_U[(E_{i,U}|A) E_{i,U}]` — the frame operator `S(A)` (Eq. (5));
* `pauliElemE E U u v = (u|S|v) = (1/d)(W(u)|S(W(v)))`, with the normalized Pauli basis
  `|v) = W(v)/√d` (Eq. (4)), `d = 2^N`.

Orientation (declared reading). Eq. (5) prints `E_{i,U} = U†|i⟩⟨i|U`, but the paper's own
evaluation of the matrix elements, Eq. (17), uses `Tr[W(u)† U|i⟩⟨i|U†]` with `U = D U₂ D† U₁`,
i.e. effects `U|i⟩⟨i|U†`; Theorem 1 is computed with that orientation (with the literal Eq. (5) its
periodic value fails, e.g. `n = 4`, `W(v) = 1⊗1⊗X⊗X`). The effects here are `U|i⟩⟨i|U†`, as in
Eq. (17).

For the brickwork ensemble `E = bwExp ν M` is the Bochner integral over independent bricks drawn from
`ν` (`brickMeasure`); every integrand used is a polynomial in the matrix entries of the gates,
hence continuous and bounded on the compact gate space, so no integrability default is involved.

The estimator of a Pauli observable `W(v)` is `f(i,U) = (W(v)|E_{i,U}) / (v|S|v)` (Eq. (7)); its
second moment is `M₂(v,ρ) = Σ_i E_U f(i,U)² (E_{i,U}|ρ)` and its variance
`σ²_BW(v,ρ) = M₂(v,ρ) − (W(v)|ρ)²` (Eq. (12)). All values are complex numbers; they are real for
Hermitian `A`, `W(v)` and `ρ`, and the theorems state their real values explicitly.
-/

open MeasureTheory

namespace BrickworkShadows

/-- The effect `E_{i,U} = U|i⟩⟨i|U†`. -/
def effect {N : ℕ} (U : Op N) (i : Basis N) : Op N := fun x y => U x i * star (U y i)

/-- The frame operator `S(A) = Σ_i E_U[(E_{i,U}|A) E_{i,U}]` (Eq. (5)) of a random unitary
`U : Ω → Op N` with expectation functional `E`. -/
noncomputable def frameOpE {N : ℕ} {Ω : Type*} (E : (Ω → ℂ) → ℂ) (U : Ω → Op N) (A : Op N) :
    Op N :=
  fun x y => ∑ i, E (fun ω => hs (effect (U ω) i) A * effect (U ω) i x y)

/-- The matrix element `(u|S|v) = (1/d)(W(u)|S(W(v)))` in the normalized Pauli basis, `d = 2^N`. -/
noncomputable def pauliElemE {N : ℕ} {Ω : Type*} (E : (Ω → ℂ) → ℂ) (U : Ω → Op N)
    (u v : PauliLabel N) : ℂ :=
  hs (W u) (frameOpE E U (W v)) / (2 : ℂ) ^ N

/-- Expectation over independent bricks drawn from `ν` (Bochner integral). -/
noncomputable def bwExp (ν : Measure U4) (M : ℕ) (f : Gates M → ℂ) : ℂ :=
  ∫ ω, f ω ∂(brickMeasure ν M)

/-- The brickwork frame operator `S_β` (bricks drawn from `ν`). -/
noncomputable def bwFrameOp (ν : Measure U4) (β : Boundary) (M : ℕ) (A : Op (2 * M)) :
    Op (2 * M) :=
  frameOpE (bwExp ν M) (circuit β M) A

/-- The brickwork frame-operator matrix element `(u|S_β|v)` (bricks drawn from `ν`). -/
noncomputable def bwFrameElem (ν : Measure U4) (β : Boundary) (M : ℕ)
    (u v : PauliLabel (2 * M)) : ℂ :=
  pauliElemE (bwExp ν M) (circuit β M) u v

/-- The estimator `f_{W(v)}(i, U) = (W(v)|E_{i,U}) / (v|S|v)` (Eq. (7)). -/
noncomputable def estimator (ν : Measure U4) (β : Boundary) (M : ℕ) (v : PauliLabel (2 * M))
    (U : Op (2 * M)) (i : Basis (2 * M)) : ℂ :=
  hs (W v) (effect U i) / bwFrameElem ν β M v v

/-- The second moment `M₂(v, ρ) = Σ_i E_U f(i,U)² (E_{i,U}|ρ)` of the estimator. -/
noncomputable def secondMoment (ν : Measure U4) (β : Boundary) (M : ℕ) (v : PauliLabel (2 * M))
    (ρ : Op (2 * M)) : ℂ :=
  ∑ i, bwExp ν M (fun ω =>
    estimator ν β M v (circuit β M ω) i ^ 2 * hs (effect (circuit β M ω) i) ρ)

/-- The variance of a single sample `σ²_BW(v, ρ) = M₂(v, ρ) − (W(v)|ρ)²` (Eq. (12)). -/
noncomputable def varianceBW (ν : Measure U4) (β : Boundary) (M : ℕ) (v : PauliLabel (2 * M))
    (ρ : Op (2 * M)) : ℂ :=
  secondMoment ν β M v ρ - hs (W v) ρ ^ 2

end BrickworkShadows


