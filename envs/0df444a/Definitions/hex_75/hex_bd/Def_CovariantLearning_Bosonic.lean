-- Prove2me | Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic
-- name    : CovariantLearning_Bosonic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:04.222469+00:00
-- url     : https://prove2.me/theorems/75bdcfdc-989f-5260-b33b-7b6b26122fd1
-- title:
--   Occupation sectors, Dicke states, B_{t,q}, coherent states, the heterodyne POVM, V_+, V_vac, U_BS, Hermite functions, the grid and J_M S_M
-- statement:
--   # Hayashi measurement via heterodyne detection: occupation encoding, coherent states,
--   heterodyne POVM, beam splitter, Hermite functions, grids
--
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 6.1 (pp. 42-45, Eqs. (285)-(301)),
--   Sec. 6.2 (pp. 45-50, Eqs. (302)-(333)).
--
--   Conventions.
--   * Total-occupation-`t` sector `F^{(t)}_μ` of the bosonic modes `μ`: basis `Occ t μ`, occupation
--     vectors `n : μ → {0, …, t}` with `|n| = t` (finite-dimensional; no unbounded operators).
--   * The Dicke state `|D^{(t)}_n⟩ = √(n!/t!) Σ_{w ∈ W_n} |w⟩` (Eq. (296)); `B_{t,μ}` maps
--     `|D^{(t)}_n⟩ ↦ |n⟩` and kills the orthogonal complement of `Sym^t` (Eq. (297)).
--   * Coherent states `|α⟩ = e^{-|α|²/2} Σ_n αⁿ/√(n!) |n⟩` (Eq. (287)); `Π_t|α⟩` has components
--     `e^{-‖α‖²/2} Π_i α_i^{n_i}/√(n_i!)` (Eq. (294)). The `q`-mode heterodyne POVM is
--     `π^{-q}|α⟩⟨α| d^{2q}α` (Lemma 17 applied to each mode), `d^{2q}α` the Lebesgue measure of
--     `ℂ^q ≅ ℝ^{2q}`.
--   * Hermite functions `φ_n(x) = H_n(x) e^{-x²/2}/(π^{1/4}√(2ⁿ n!))` (Eq. (311)), written with
--     Mathlib's probabilists' Hermite polynomials `He_n` through `H_n(x) = 2^{n/2} He_n(√2 x)`.
--   * Single-mode position representation `⟨x|n⟩ = φ_n(x)`, momentum representation
--     `⟨p|ψ⟩ = (2π)^{-1/2} ∫ e^{-ipy} ψ(y) dy` (so `⟨p|n⟩ = (-i)ⁿ φ_n(p)`). The 50:50 beam splitter with
--     output modes `A = (a+b)/√2`, `B = (a-b)/√2` acts on two-mode wave functions by
--     `(U_BS Ψ)(x_A, x_B) = Ψ((x_A + x_B)/√2, (x_A - x_B)/√2)`.
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 6.1 (pp. 42-45, Eqs. (285)-(301)), Sec. 6.2 (pp. 45-48, Eqs. (302)-(313))

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# Hayashi measurement via heterodyne detection: occupation encoding, coherent states,
heterodyne POVM, beam splitter, Hermite functions, grids

Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 6.1 (pp. 42-45, Eqs. (285)-(301)),
Sec. 6.2 (pp. 45-50, Eqs. (302)-(333)).

Conventions.
* Total-occupation-`t` sector `F^{(t)}_μ` of the bosonic modes `μ`: basis `Occ t μ`, occupation
  vectors `n : μ → {0, …, t}` with `|n| = t` (finite-dimensional; no unbounded operators).
* The Dicke state `|D^{(t)}_n⟩ = √(n!/t!) Σ_{w ∈ W_n} |w⟩` (Eq. (296)); `B_{t,μ}` maps
  `|D^{(t)}_n⟩ ↦ |n⟩` and kills the orthogonal complement of `Sym^t` (Eq. (297)).
* Coherent states `|α⟩ = e^{-|α|²/2} Σ_n αⁿ/√(n!) |n⟩` (Eq. (287)); `Π_t|α⟩` has components
  `e^{-‖α‖²/2} Π_i α_i^{n_i}/√(n_i!)` (Eq. (294)). The `q`-mode heterodyne POVM is
  `π^{-q}|α⟩⟨α| d^{2q}α` (Lemma 17 applied to each mode), `d^{2q}α` the Lebesgue measure of
  `ℂ^q ≅ ℝ^{2q}`.
* Hermite functions `φ_n(x) = H_n(x) e^{-x²/2}/(π^{1/4}√(2ⁿ n!))` (Eq. (311)), written with
  Mathlib's probabilists' Hermite polynomials `He_n` through `H_n(x) = 2^{n/2} He_n(√2 x)`.
* Single-mode position representation `⟨x|n⟩ = φ_n(x)`, momentum representation
  `⟨p|ψ⟩ = (2π)^{-1/2} ∫ e^{-ipy} ψ(y) dy` (so `⟨p|n⟩ = (-i)ⁿ φ_n(p)`). The 50:50 beam splitter with
  output modes `A = (a+b)/√2`, `B = (a-b)/√2` acts on two-mode wave functions by
  `(U_BS Ψ)(x_A, x_B) = Ψ((x_A + x_B)/√2, (x_A - x_B)/√2)`.
-/

namespace CovariantLearning

open MeasureTheory

attribute [local instance] Classical.propDecidable

section Occupation

/-- Occupation vectors of the modes `μ` with total occupation `t`. -/
abbrev Occ (t : ℕ) (μ : Type*) [Fintype μ] := {n : μ → Fin (t + 1) // ∑ i, (n i : ℕ) = t}

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- Occupation vector of a word `w ∈ μ^t`. -/
def occOf {t : ℕ} (w : Fin t → μ) (j : μ) : ℕ := (Finset.univ.filter fun r => w r = j).card

/-- `n! = Π_i n_i!`. -/
def occFact {t : ℕ} (n : Occ t μ) : ℕ := ∏ i, (n.1 i : ℕ).factorial

/-- The normalized Dicke state `|D^{(t)}_n⟩` (Eq. (296)). -/
def dicke {t : ℕ} (n : Occ t μ) : (Fin t → μ) → ℂ := fun w =>
  if ∀ j, occOf w j = (n.1 j : ℕ) then
    (Real.sqrt ((occFact n : ℝ) / t.factorial) : ℂ) else 0

/-- The occupation encoding `B_{t,μ} = Σ_n |n⟩⟨D^{(t)}_n|` (Eq. (297)). -/
def Bocc (t : ℕ) (μ : Type*) [Fintype μ] [DecidableEq μ] :
    Matrix (Occ t μ) (Fin t → μ) ℂ :=
  Matrix.of fun n w => star (dicke n w)

/-- The total-occupation-`t` component `Π_t|α⟩` of the `q`-mode coherent state (Eq. (294)). -/
def cohOcc (t q : ℕ) (α : Fin q → ℂ) : Occ t (Fin q) → ℂ := fun n =>
  (Real.exp (-(vnorm α) ^ 2 / 2) : ℂ) *
    ∏ i, α i ^ (n.1 i : ℕ) / (Real.sqrt ((n.1 i : ℕ).factorial) : ℂ)

/-- The density of the POVM `E_{t,q}(dα) = π^{-q} B† Π_t |α⟩⟨α| Π_t B d^{2q}α` (Eq. (301)). -/
def hetDensity (t q : ℕ) (α : Fin q → ℂ) : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ :=
  ((Real.pi ^ q)⁻¹ : ℂ) • ((Bocc t (Fin q))ᴴ * outer (cohOcc t q α) (cohOcc t q α) * Bocc t (Fin q))

/-- The operator `E_{t,q}(A)` of the POVM on `Sym^t(ℂ^q)` induced by `B_{t,q}` followed by
heterodyne detection of every mode (Theorem 16). -/
def hetOp (t q : ℕ) (A : Set (Fin q → ℂ)) : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ :=
  matIntegral (volume.restrict A) (hetDensity t q)

/-- The outcome law `A ↦ Tr[ρ E_{t,q}(A)]` of the heterodyne realization. -/
def hetLaw (t q : ℕ) (ρ : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) : Measure (Fin q → ℂ) :=
  volume.withDensity fun α => ENNReal.ofReal ((ρ * hetDensity t q α).trace.re)

/-- The Hayashi POVM element `H_{t,q}(A) = D_{t,q} ∫_A |u⟩⟨u|^{⊗t} du` (Eq. (22)). -/
def hayashiOp (t q : ℕ) (A : Set (Fin q → ℂ)) : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ :=
  matIntegral ((sphereUnif (Fin q)).restrict A) fun u =>
    ((symDim t q : ℂ)) • outer (tpowVec t u) (tpowVec t u)

/-- Polar coordinates `α ↦ (s, u) = (‖α‖₂², α/‖α‖₂)` (Theorem 16). -/
def polar {q : ℕ} (α : Fin q → ℂ) : ℝ × (Fin q → ℂ) :=
  (vnorm α ^ 2, ((vnorm α : ℂ)⁻¹) • α)

/-- The Gamma density `g_k(s) = e^{-s} s^{k-1}/Γ(k)` (Eq. (285)). -/
def gammaDens (k : ℕ) (s : ℝ) : ℝ := Real.exp (-s) * s ^ (k - 1) / Real.Gamma k

/-- `V_+^{⊗t}`: append `|+⟩` to each of the `t` qudits, `|i⟩ ↦ |i⟩ ⊗ |+⟩ ∈ ℂ^q ⊗ ℂ²`, with the
product basis `|i, b⟩` (Lemma 19). -/
def VplusT (t q : ℕ) : Matrix (Fin t → Fin q × Fin 2) (Fin t → Fin q) ℂ :=
  Matrix.of fun w' w =>
    if ∀ r, (w' r).1 = w r then ((Real.sqrt 2 : ℂ)⁻¹) ^ t else 0

/-- `V_vac`: add one vacuum mode `(i, 1)` next to every mode `i = (i, 0)` (Lemma 19). -/
def Vvac (t q : ℕ) : Matrix (Occ t (Fin q × Fin 2)) (Occ t (Fin q)) ℂ :=
  Matrix.of fun n' n =>
    if ∀ i, (n'.1 (i, 0) : ℕ) = n.1 i ∧ (n'.1 (i, 1) : ℕ) = 0 then 1 else 0

/-- Matrix element `⟨m₁, m₂|U_BS|n₁, n₂⟩` of the 50:50 beam splitter with
`U_BS a† U_BS† = (A† + B†)/√2`, `U_BS b† U_BS† = (A† - B†)/√2`, `U_BS|0,0⟩ = |0,0⟩`:
the coefficient of `|m₁, m₂⟩` in `(A†+B†)^{n₁}(A†-B†)^{n₂}|0,0⟩/√(2^{n₁+n₂} n₁! n₂!)`. -/
def bsAmp (n₁ n₂ m₁ m₂ : ℕ) : ℝ :=
  if m₁ + m₂ = n₁ + n₂ then
    (∑ j ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
      if j + l = m₁ then (n₁.choose j : ℝ) * (n₂.choose l) * (-1) ^ (n₂ - l) else 0) *
      Real.sqrt ((m₁.factorial : ℝ) * m₂.factorial) /
        Real.sqrt (2 ^ (n₁ + n₂) * (n₁.factorial : ℝ) * n₂.factorial)
  else 0

/-- `U_BS^{⊗q}` on the pairs `((i,0), (i,1))`, restricted to the total-occupation-`t` sector. -/
def UBSq (t q : ℕ) : Matrix (Occ t (Fin q × Fin 2)) (Occ t (Fin q × Fin 2)) ℂ :=
  Matrix.of fun m n => ∏ i, (bsAmp (n.1 (i, 0)) (n.1 (i, 1)) (m.1 (i, 0)) (m.1 (i, 1)) : ℂ)

end Occupation

section SingleMode

/-- The Hermite function `φ_n(x) = H_n(x) e^{-x²/2}/(π^{1/4}√(2ⁿ n!))` (Eq. (311)), with
`H_n(x) = 2^{n/2} He_n(√2 x)`. -/
def hermiteFn (n : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval (Real.sqrt 2 * x) *
    Real.exp (-x ^ 2 / 2) / (Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (n.factorial))

/-- Position wave function `χ(x) = Σ_{n ≤ N} χ_n φ_n(x)` of a finite-particle single-mode state
with occupation amplitudes `χ_0, …, χ_N`. -/
def waveFn {N : ℕ} (χ : Fin (N + 1) → ℂ) (x : ℝ) : ℂ := ∑ n, χ n * hermiteFn n x

/-- The two-mode wave function `(U_BS(|χ⟩ ⊗ |0⟩))(x_A, x_B)` in the position representation. -/
def bsOutWave {N : ℕ} (χ : Fin (N + 1) → ℂ) (xA xB : ℝ) : ℂ :=
  waveFn χ ((xA + xB) / Real.sqrt 2) * hermiteFn 0 ((xA - xB) / Real.sqrt 2)

/-- The heterodyne measurement functional `K_{x,p}|χ⟩ = (⟨x|_A ⟨p|_B) U_BS(|χ⟩|0⟩)`
(Lemma 17): position `x` of mode `A`, momentum `p` of mode `B`. -/
def hetK {N : ℕ} (χ : Fin (N + 1) → ℂ) (x p : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
    ∫ y : ℝ, Complex.exp (-(p : ℂ) * y * Complex.I) * bsOutWave χ x y

/-- Fock amplitude `⟨n|α⟩ = e^{-|α|²/2} αⁿ/√(n!)` of a coherent state (Eq. (287)). -/
def cohAmp (n : ℕ) (α : ℂ) : ℂ :=
  (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * α ^ n / (Real.sqrt n.factorial : ℂ)

/-- `⟨α|χ⟩` for a finite-particle state `χ`. -/
def cohBraket {N : ℕ} (α : ℂ) (χ : Fin (N + 1) → ℂ) : ℂ :=
  ∑ n : Fin (N + 1), star (cohAmp n α) * χ n

end SingleMode

section Grid

/-- The grid spacing `h = √(2π/M)` (Sec. 6.2). -/
def gridH (M : ℕ) : ℝ := Real.sqrt (2 * Real.pi / M)

/-- The signed grid index `j ∈ G_M = {-M/2, …, M/2 - 1}` of `j₀ ∈ Fin M`. -/
def gridIdx {M : ℕ} (j : Fin M) : ℤ := (j : ℤ) - (M / 2 : ℕ)

/-- The cell `I_j = [jh - h/2, jh + h/2)` (Sec. 6.2). -/
def gridCell (M : ℕ) (j : Fin M) : Set ℝ :=
  Set.Ico ((gridIdx j : ℝ) * gridH M - gridH M / 2) ((gridIdx j : ℝ) * gridH M + gridH M / 2)

/-- `J_M S_M f`: the piecewise constant function equal to `f(jh)` on each cell `I_j` and `0`
outside the grid (`S_M f = √h Σ_j f(jh)|j⟩`, `J_M|j⟩ = h^{-1/2} 1_{I_j}`, Eqs. (312)-(313)). -/
def gridSampleEmbed {E : Type*} [Zero E] (M : ℕ) (f : ℝ → E) (x : ℝ) : E :=
  if h : ∃ j : Fin M, x ∈ gridCell M j then f ((gridIdx h.choose : ℝ) * gridH M) else 0

end Grid

end CovariantLearning


