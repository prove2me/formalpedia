-- Prove2me | Definitions.hex_45.hex_79.Def_BulkSpectralGap_Instances
-- name    : BulkSpectralGap_Instances
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:13.541191+00:00
-- url     : https://prove2.me/theorems/45796d75-3ea8-5733-836f-38957c4e2f16
-- title:
--   Exactly encoded instances, universal machines, promise sets and computability notions
-- statement:
--   The computational setting of Theorem 3.1 and Corollaries 3.2, 3.6.
--
--   1. **Exact algebraic codes.** An algebraic number is given by a nonzero integer polynomial and a closed rational box containing exactly one of its complex roots; the code denotes that root.
--   2. **Instances.** A 1D instance is a local dimension $q\ge1$ and the codes of the entries of Hermitian $h^{(1)}\in M_q(\mathbb C)$, $h^{(2)}\in M_{q^2}(\mathbb C)$; it induces the translation-invariant nearest-neighbour chain on $\mathbb Z$ with these terms and its $\Delta_{\mathrm{bulk}}$. A 2D instance gives an on-site term and the horizontal and vertical bond terms on $\mathbb Z^2$.
--   3. **Promise of Theorem 3.1.** Either $\Delta_{\mathrm{bulk}}\ge1$, or the system is strongly bulk-gapless with $\operatorname{Spec}(H_\omega)=[0,\infty)$ for every KMS ground state $\omega$.
--   4. **The product state** $\omega_A=\bigotimes_i|A\rangle$ of a fixed basis vector, the projection $P^A_0$ and $\langle P^A_0\rangle_{\max}=\sup\{\omega(P^A_0)\mid\omega\text{ a KMS ground state}\}$ (Eqs. (S65), (S118)).
--   5. **Computation.** Algorithms are computable or partial recursive functions on codes. The fixed universal Turing machine $M$ is a universal partial recursive code $u$, and "$M(m)$ halts" means that $u$ halts on input $m$.
--   6. **Norm bounds.** $\|h\|\le C$ for Hermitian $h$ means $-C\le h\le C$.
--
--   These definitions make the decision problems of Section 3 precise.
--
--   **Formalization Note** Rationals are encoded as $(z,k)\mapsto z/(k+1)$. Matrix entries are listed row-major; for $h^{(2)}$ the basis pair $(i_1,i_2)$ (left site, right site) has index $i_1q+i_2$. A valid instance has the right list lengths, valid codes and Hermitian terms. $|A\rangle$ is the first basis vector. Universality of $u$ is $u.\mathrm{eval}\langle\mathrm{encode}\,c,n\rangle=c.\mathrm{eval}\,n$ for every code $c$ (Mathlib `Nat.Partrec.Code`).
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Theorem 3.1, Corollary 3.2 (pp. 24-25), Eq. (S65) (p. 27), Corollary 3.6 and Eq. (S118) (pp. 35-36), Section 5.2 (p. 47)

import Mathlib
import Definitions.hex_ff.hex_47.Def_BulkSpectralGap_Lattices
import Definitions.hex_eb.hex_79.Def_BulkSpectralGap_BulkHamiltonian

open Matrix
open scoped ComplexOrder ENNReal

noncomputable section

namespace BulkSpectralGap

/-!
# Exactly encoded instances, universal machines, and computability notions

arXiv:2606.03836v5, Theorem 3.1, Corollary 3.2 (pp. 24–25), Corollary 3.6 (p. 35) and
Section 5.2 (p. 47): translation-invariant nearest-neighbour systems "specified by local
interaction matrices with exactly encoded algebraic entries", "a fixed universal Turing machine
`M`", RE/coRE membership and hardness of promise problems, computable convergence rates.

**Formalization Note.**
* An algebraic number is encoded exactly (`AlgCode`) by the integer coefficients of a nonzero
  polynomial (constant term first) and a closed rational box `[x₀, x₁] × [y₀, y₁]` containing
  exactly one complex root of it; the code denotes that root (`AlgCode.val`). A rational is
  encoded as `(z, k) ↦ z / (k + 1)`.
* `Inst` (1D chain) is `(q, codes of h₁, codes of h₂)`, the entries of `h₁ ∈ M_q(ℂ)` and
  `h₂ ∈ M_{q²}(ℂ)` listed row-major (the pair `(i₁, i₂)` of basis indices of the two sites has
  index `i₁ q + i₂`). `Inst.IsValid` asks `q ≥ 1`, the right lengths, every code valid (so every
  entry is algebraic), and `h₁, h₂` Hermitian. `Inst.dyn` is the translation-invariant
  nearest-neighbour chain of Eq. (S62) with these terms, `Inst.bulkGap` its `Δ_bulk`. `Inst2` is
  the analogue on `ℤ²` (on-site, horizontal and vertical terms).
* All these types are `Primcodable` (lists and products of `ℕ`, `ℤ`); "algorithm" means a
  `Computable` / `Partrec` function on codes.
* The fixed universal Turing machine is a code `u : Nat.Partrec.Code` with
  `u.eval ⟨encode c, n⟩ = c.eval n` for all codes `c` and inputs `n` (`IsUniversal`);
  "`M(m)` halts" is `(u.eval m).Dom` (`Halts`).
* `‖h‖ ≤ C` for Hermitian `h` is `−C ≤ h ≤ C` (`OpNormLE`).
-/

/-- Exact rational code `(z, k) ↦ z / (k + 1)`. -/
abbrev RatCode := ℤ × ℕ

/-- Value of a rational code. -/
def RatCode.val (r : RatCode) : ℚ := r.1 / ((r.2 : ℚ) + 1)

/-- Exact code of an algebraic number: integer polynomial coefficients (constant term first) and
an isolating box `[re₀, re₁] × [im₀, im₁]` with rational corners. -/
abbrev AlgCode := List ℤ × RatCode × RatCode × RatCode × RatCode

namespace AlgCode

/-- The polynomial of a code. -/
def poly (c : AlgCode) : Polynomial ℤ :=
  ∑ i : Fin c.1.length, Polynomial.C (c.1.get i) * Polynomial.X ^ (i : ℕ)

/-- Roots of the polynomial in the closed box of the code. -/
def rootsInBox (c : AlgCode) : Set ℂ :=
  {z | Polynomial.aeval z c.poly = 0 ∧
    ((c.2.1.val : ℝ) ≤ z.re ∧ z.re ≤ (c.2.2.1.val : ℝ)) ∧
    ((c.2.2.2.1.val : ℝ) ≤ z.im ∧ z.im ≤ (c.2.2.2.2.val : ℝ))}

/-- A valid code: nonzero polynomial with exactly one root in the box. -/
def IsValid (c : AlgCode) : Prop := c.poly ≠ 0 ∧ ∃! z, z ∈ c.rootsInBox

open Classical in
/-- The algebraic number denoted by a code (the unique root in the box; `0` for invalid codes). -/
def val (c : AlgCode) : ℂ := if h : ∃ z, z ∈ c.rootsInBox then Classical.choose h else 0

end AlgCode

/-- An exactly encoded 1D translation-invariant nearest-neighbour instance
`(q, entries of h₁, entries of h₂)`. -/
abbrev Inst := ℕ × List AlgCode × List AlgCode

namespace Inst

/-- Local dimension `q`. -/
def dim (x : Inst) : ℕ := x.1

/-- The on-site term `h₁ ∈ M_q(ℂ)`. -/
def h₁ (x : Inst) : Matrix (Fin x.dim) (Fin x.dim) ℂ :=
  fun i j => (x.2.1.getD ((i : ℕ) * x.dim + j) default).val

/-- The nearest-neighbour term `h₂ ∈ M_{q²}(ℂ)`, first tensor factor at the left site. -/
def h₂ (x : Inst) : Matrix (Fin x.dim × Fin x.dim) (Fin x.dim × Fin x.dim) ℂ :=
  fun i j => (x.2.2.getD
    (((i.1 : ℕ) * x.dim + i.2) * (x.dim * x.dim) + ((j.1 : ℕ) * x.dim + j.2)) default).val

/-- A valid instance: `q ≥ 1`, lists of the right length, valid algebraic codes, Hermitian terms. -/
def IsValid (x : Inst) : Prop :=
  0 < x.dim ∧ x.2.1.length = x.dim ^ 2 ∧ x.2.2.length = x.dim ^ 4 ∧
    (∀ c ∈ x.2.1, c.IsValid) ∧ (∀ c ∈ x.2.2, c.IsValid) ∧ x.h₁ᴴ = x.h₁ ∧ x.h₂ᴴ = x.h₂

/-- The dynamical system on the chain `ℤ` induced by the instance (Eq. (S62)). -/
def dyn (x : Inst) : Dyn ℤ (Fin x.dim) := chainDyn x.h₁ x.h₂

/-- `Δ_bulk` of the instance. -/
def bulkGap (x : Inst) : ℝ≥0∞ := x.dyn.bulkGap

/-- The instance is strongly bulk-gapless with `Spec(H_ω) = [0, ∞)` for every KMS ground state
(the gapless side of the promise of Theorem 3.1). -/
def GaplessHalfLine (x : Inst) : Prop :=
  IsStronglyBulkGapless x.dyn ∧ ∀ ω, x.dyn.IsKMSGroundState ω → SpecIsHalfLine x.dyn ω

/-- The promise of Theorem 3.1: a valid instance with `Δ_bulk ≥ 1`, or strongly bulk-gapless
with `Spec(H_ω) = [0, ∞)` for every KMS ground state. -/
def InPromise (x : Inst) : Prop := x.IsValid ∧ (1 ≤ x.bulkGap ∨ x.GaplessHalfLine)

/-- The product state `ω_A = ⊗|A⟩` of the first basis vector `|A⟩ = e₀` (Eq. (S65)). -/
def omegaA (x : Inst) : Functional ℤ (Fin x.dim) :=
  ⟨fun _ a => if h : 0 < x.dim then a (fun _ => ⟨0, h⟩) (fun _ => ⟨0, h⟩) else 0⟩

/-- The one-site projection `P^A_0 = |A⟩⟨A|` at site `0`. -/
def projA0 (x : Inst) : LocObs ℤ (Fin x.dim) :=
  ⟨{0}, single 0 (fun i j => if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0)⟩

/-- `⟨P^A_0⟩_max = sup {ω(P^A_0) | ω a KMS ground state}` (Eq. (S25) at `γ = 0`; Eq. (S118)). -/
def maxProjA0 (x : Inst) : EReal :=
  sSup ((fun ω : Functional ℤ (Fin x.dim) => (((ω.eval x.projA0).re : ℝ) : EReal)) ''
    {ω | x.dyn.IsKMSGroundState ω})

end Inst

/-- An exactly encoded 2D translation-invariant nearest-neighbour instance on `ℤ²`
`(q, entries of h₁, entries of h_row, entries of h_col)`. -/
abbrev Inst2 := ℕ × List AlgCode × List AlgCode × List AlgCode

namespace Inst2

/-- Local dimension. -/
def dim (x : Inst2) : ℕ := x.1

/-- Decode a row-major list of algebraic codes into a two-site matrix. -/
def twoSite (q : ℕ) (l : List AlgCode) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  fun i j => (l.getD (((i.1 : ℕ) * q + i.2) * (q * q) + ((j.1 : ℕ) * q + j.2)) default).val

/-- On-site term. -/
def h₁ (x : Inst2) : Matrix (Fin x.dim) (Fin x.dim) ℂ :=
  fun i j => (x.2.1.getD ((i : ℕ) * x.dim + j) default).val

/-- Horizontal bond term (first factor at `x`, second at `x + e₀`). -/
def hr (x : Inst2) : Matrix (Fin x.dim × Fin x.dim) (Fin x.dim × Fin x.dim) ℂ :=
  twoSite x.dim x.2.2.1

/-- Vertical bond term (first factor at `x`, second at `x + e₁`). -/
def hc (x : Inst2) : Matrix (Fin x.dim × Fin x.dim) (Fin x.dim × Fin x.dim) ℂ :=
  twoSite x.dim x.2.2.2

/-- A valid 2D instance. -/
def IsValid (x : Inst2) : Prop :=
  0 < x.dim ∧ x.2.1.length = x.dim ^ 2 ∧ x.2.2.1.length = x.dim ^ 4 ∧
    x.2.2.2.length = x.dim ^ 4 ∧ (∀ c ∈ x.2.1, c.IsValid) ∧ (∀ c ∈ x.2.2.1, c.IsValid) ∧
    (∀ c ∈ x.2.2.2, c.IsValid) ∧ x.h₁ᴴ = x.h₁ ∧ x.hrᴴ = x.hr ∧ x.hcᴴ = x.hc

/-- The dynamical system on `ℤ²` induced by the instance, `Λ(L) = {−L,…,L}²`. -/
def dyn (x : Inst2) : Dyn (Fin 2 → ℤ) (Fin x.dim) := planarDyn x.h₁ x.hr x.hc

end Inst2

/-- Operator-norm bound `‖h‖ ≤ C` for a Hermitian matrix, as `−C ≤ h ≤ C`. -/
def OpNormLE {n : Type} [Fintype n] [DecidableEq n] (h : Matrix n n ℂ) (C : ℝ) : Prop :=
  ((C : ℂ) • (1 : Matrix n n ℂ) - h).PosSemidef ∧ ((C : ℂ) • (1 : Matrix n n ℂ) + h).PosSemidef

/-- `u` is a universal partial recursive code (the fixed universal Turing machine `M`). -/
def IsUniversal (u : Nat.Partrec.Code) : Prop :=
  ∀ (c : Nat.Partrec.Code) (n : ℕ), u.eval (Nat.pair (Encodable.encode c) n) = c.eval n

/-- `M(m)` halts. -/
def Halts (u : Nat.Partrec.Code) (m : ℕ) : Prop := (u.eval m).Dom

end BulkSpectralGap


