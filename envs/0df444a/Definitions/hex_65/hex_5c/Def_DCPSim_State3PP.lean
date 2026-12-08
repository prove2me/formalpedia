-- Prove2me | Definitions.hex_65.hex_5c.Def_DCPSim_State3PP
-- name    : DCPSim_State3PP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:10.515297+00:00
-- url     : https://prove2.me/theorems/655c5ce4-6143-5837-96e3-3d20f6eb8ac6
-- title:
--   3PP states, compatible Pauli measurements and the cases (1), (2a), (2b), (2c) of an $X(m)$ measurement
-- statement:
--   * $|S|^{-1/2}\sum_{x\in S}\omega_8^{q(x)}|x\rangle$ for $S\subseteq\mathbb F_2^n$ and $q:\mathbb F_2^n\to\mathbb Z_8$.
--   * A 3PP state (Definition 4): $\psi=e^{i\theta}|S|^{-1/2}\sum_{x\in S}\omega_8^{q(x)}|x\rangle$ with $S$ a nonempty affine subspace of $\mathbb F_2^n$ and $q$ a third-order phase polynomial.
--   * A projective measurement of a Pauli operator $P$ is compatible with $\psi$ (Definition 5) if every outcome of nonzero probability leaves a 3PP state.
--   * For $S=x_0\oplus V$, $q$ and $m$: (2a) $\Delta_mq=4f$ on $S$ with $f$ affine; (2b) $\Delta_mq=2+4g$ on $S$ with $2g$ equal on $S$ to a third-order phase polynomial; (2c) $\Delta_mq=(-1)^hd$ on $S$ with $h$ affine and $d\in\{1,3,5,7\}$ (Theorem 1 with $e_a$ replaced by $m$, Section III C).
--   * The case labels of a 3PP state $\psi$ and the measurement of $X(m)$: case (1) $m\notin V$; cases (2a)-(2c) $m\in V$ and the corresponding condition for a representation $(S,q)$ of $\psi$. $\psi$ is deterministic for $X(m)$ if $X(m)\psi=\pm\psi$.
--
--   **Formalization Note** "Affine $f:S\to\mathbb F_2$" is the restriction to $S$ of an affine map on $\mathbb F_2^n$ (every affine function on an affine subspace extends). The support $S$ of a 3PP state is $\operatorname{supp}\psi$, and for $m\in V$ the values of $\Delta_mq$ on $S$ do not depend on the chosen $q$ or global phase, so the existential case labels are properties of the state.
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Definitions 4-5, p. 5; Theorem 1 and Section III C, pp. 6-7

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly

namespace DCPSim

/-!
# 3PP states, compatible measurements and the cases of an `X(m)` measurement

arXiv:2610.06811v1, Definitions 4–5 (p. 5), Theorem 1 (pp. 6–7) and Section III C (p. 7).

* `ppVec S q = |S|^{-1/2} ∑_{x ∈ S} ω₈^{q(x)} |x⟩` for a finite set `S ⊆ 𝔽₂ⁿ` and `q : 𝔽₂ⁿ → ℤ₈`.
* `IsPPRep ψ S q`: `S` is a nonempty affine subspace of `𝔽₂ⁿ`, `q` is a third-order phase
  polynomial, and `ψ = e^{iθ} ppVec S q` for some `θ ∈ ℝ` ((2.9), up to global phase).
* `Is3PP ψ` (Definition 4): some such `S, q` exist.
* `MeasCompatible P ψ` (Definition 5): every outcome of nonzero probability of the projective
  measurement of `P` leaves a 3PP post-measurement state.
* For an affine `S = x₀ ⊕ V` (`V = S.direction`), a phase polynomial `q` and `m ∈ 𝔽₂ⁿ`, the
  conditions of Theorem 1 with `e_a` replaced by `m` (Section III C), on `S`:
  `Case2aRep`: `Δ_m q = 4f` on `S` for an affine `f`; `Case2bRep`: `Δ_m q = 2 + 4g` on `S` with
  `2g` equal on `S` to a third-order phase polynomial; `Case2cRep`: `Δ_m q = (−1)^{h} d` on `S`
  with `h` affine and `d ∈ {1,3,5,7}`. "Affine `f : S → 𝔽₂`" is read as the restriction to `S` of
  an affine function on `𝔽₂ⁿ` (every affine function on an affine subspace extends).
* The case labels of a state `ψ` and an `X(m)` measurement: `XCase1 ψ m` (case (1): `m ∉ V`),
  `XCase2a/2b/2c ψ m` (`m ∈ V` and the condition holds for a representation of `ψ`). The support
  `S = supp ψ` is determined by `ψ`, and `Δ_m q` on `S` is independent of the representation
  when `m ∈ V`.
* `IsXDeterministic ψ m`: `ψ` is an eigenvector of `X(m)`.
-/

variable {n : ℕ}

/-- `|S|^{-1/2} ∑_{x ∈ S} ω₈^{q(x)}|x⟩`. -/
noncomputable def ppVec (S : Set (Bits n)) (q : Bits n → ZMod 8) : Bits n → ℂ :=
  S.indicator fun x => ((Real.sqrt (S.ncard : ℝ))⁻¹ : ℂ) * w8 (q x)

/-- `ψ = e^{iθ} |S|^{-1/2} ∑_{x ∈ S} ω₈^{q(x)}|x⟩` with `S` nonempty affine and `q` a third-order
phase polynomial. -/
def IsPPRep (ψ : Bits n → ℂ) (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) :
    Prop :=
  (S : Set (Bits n)).Nonempty ∧ IsThirdOrderPP q ∧
    ∃ θ : ℝ, ψ = Complex.exp (θ * Complex.I) • ppVec (S : Set (Bits n)) q

/-- A 3PP state (Definition 4). -/
def Is3PP (ψ : Bits n → ℂ) : Prop :=
  ∃ (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8), IsPPRep ψ S q

/-- A measurement of `P` is compatible with `ψ` (Definition 5). -/
def MeasCompatible (P : Mat n) (ψ : Bits n → ℂ) : Prop :=
  ∀ μ : ZMod 2, (pauliProj P μ).mulVec ψ ≠ 0 → Is3PP (postState P μ ψ)

/-- Case (2a) condition on `S`: `Δ_m q(x) = 4 f(x)` for an affine `f`. -/
def Case2aRep (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m : Bits n) : Prop :=
  ∃ f : Bits n → ZMod 2, IsAffineF2 f ∧ ∀ x ∈ S, dderiv m q x = 4 * bitCast (f x)

/-- Case (2b) condition on `S`: `Δ_m q(x) = 2 + 4 g(x)` with `2g` a third-order phase polynomial
on `S`. -/
def Case2bRep (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m : Bits n) : Prop :=
  ∃ g : Bits n → ZMod 2,
    (∃ p : Bits n → ZMod 8, IsThirdOrderPP p ∧ ∀ x ∈ S, p x = 2 * bitCast (g x)) ∧
    ∀ x ∈ S, dderiv m q x = 2 + 4 * bitCast (g x)

/-- Case (2c) condition on `S`: `Δ_m q(x) = (−1)^{h(x)} d` with `h` affine, `d ∈ {1,3,5,7}`. -/
def Case2cRep (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m : Bits n) : Prop :=
  ∃ (h : Bits n → ZMod 2) (d : ZMod 8), IsAffineF2 h ∧ (d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) ∧
    ∀ x ∈ S, dderiv m q x = (-1 : ZMod 8) ^ (h x).val * d

/-- Case (1) of an `X(m)` measurement on the 3PP state `ψ`: `m ∉ V`. -/
def XCase1 (ψ : Bits n → ℂ) (m : Bits n) : Prop :=
  ∃ S q, IsPPRep ψ S q ∧ m ∉ S.direction

/-- Case (2a) of an `X(m)` measurement on the 3PP state `ψ`. -/
def XCase2a (ψ : Bits n → ℂ) (m : Bits n) : Prop :=
  ∃ S q, IsPPRep ψ S q ∧ m ∈ S.direction ∧ Case2aRep S q m

/-- Case (2b) of an `X(m)` measurement on the 3PP state `ψ`. -/
def XCase2b (ψ : Bits n → ℂ) (m : Bits n) : Prop :=
  ∃ S q, IsPPRep ψ S q ∧ m ∈ S.direction ∧ Case2bRep S q m

/-- Case (2c) of an `X(m)` measurement on the 3PP state `ψ`. -/
def XCase2c (ψ : Bits n → ℂ) (m : Bits n) : Prop :=
  ∃ S q, IsPPRep ψ S q ∧ m ∈ S.direction ∧ Case2cRep S q m

/-- The `X(m)` measurement is deterministic on `ψ`: `X(m)ψ = ±ψ`. -/
def IsXDeterministic (ψ : Bits n → ℂ) (m : Bits n) : Prop :=
  (Xs m).mulVec ψ = ψ ∨ (Xs m).mulVec ψ = -ψ

end DCPSim


