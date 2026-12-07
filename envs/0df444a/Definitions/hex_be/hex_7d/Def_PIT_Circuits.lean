-- Prove2me | Definitions.hex_be.hex_7d.Def_PIT_Circuits
-- name    : PIT_Circuits
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T10:21:44.469129+00:00
-- url     : https://prove2.me/theorems/be7d1dbf-9f9a-55fe-b2f4-6a4104be6c31
-- title:
--   Arithmetic circuits, their size, and polynomial size bounds
-- statement:
--   The algebraic-complexity model in which the mission's lower-bound question is posed (Valiant 1979).
--
--   1. `PIT.ArithCircuit K ν` is the inductive type of *arithmetic circuits* over a coefficient type `K` with variables indexed by a type `ν`: a circuit is a formal expression tree whose leaves are either constants `const c` (with `c : K`) or variables `var v` (with `v : ν`), and whose internal gates are binary addition `add`, binary multiplication `mul` and scalar multiplication `smul c a`.
--   2. `PIT.ArithCircuit.eval` is the semantics: it maps a circuit to the polynomial it computes in `MvPolynomial ν K`, the polynomial ring $K[\nu]$, by interpreting `const` as the constant polynomial, `var` as the corresponding indeterminate `MvPolynomial.X v`, and the gates as ring addition, ring multiplication and scalar multiplication respectively.
--   3. `PIT.ArithCircuit.size` is the *gate count*: a leaf has size $1$, and a binary gate adds $1$ to the sum of the sizes of its two inputs, while a scalar multiplication adds $1$ to the size of its input.
--   4. `PIT.IsPolyBound s` says that a size function $s : \mathbb{N} \to \mathbb{N}$ is *polynomially bounded*: there exist constants $c, k$ with $s(n) \le c \cdot n^k + c$ for all $n$.
--
--   **Formalization Note.** `eval` is `noncomputable` (it lands in `MvPolynomial`, which is noncomputable in Mathlib); `size` and `IsPolyBound` are plain definitions. The variable index type `ν` is arbitrary, so the model covers any family of variable sets; the mission instantiates it with $\nu = \mathrm{Fin}\, n \times \mathrm{Fin}\, n$.
-- source:
--   Open problem (Valiant 1979 algebraic model): the standard definition of arithmetic circuits, gate size, and polynomial boundedness. Leslie G. Valiant, "The complexity of computing the permanent", Theoretical Computer Science 8 (1979), 189-201, https://doi.org/10.1016/0304-3975(79)90044-6

import Mathlib

/-!
# PIT — arithmetic circuits and polynomial size bounds

Arithmetic circuits over a commutative ring $K$ (the standard algebraic-complexity
model of Valiant 1979): a circuit is a formal expression built from constants,
variables, additions, multiplications and scalar multiplications; its size is the
number of gates; its semantics is a polynomial in $K[\nu] = $ `MvPolynomial ν K`.
A family of circuits is *polynomially bounded* when its sizes are bounded by a
polynomial — the algebraic analogue of the Boolean class $\mathrm{P}$.
-/

namespace PIT

/-- An arithmetic circuit over constants from `K` and variables indexed by `ν`:
a formal expression tree with constant leaves, variable leaves, binary addition
gates, binary multiplication gates and scalar multiplication gates. -/
inductive ArithCircuit (K : Type) (ν : Type) : Type where
  | const : K → ArithCircuit K ν
  | var : ν → ArithCircuit K ν
  | add : ArithCircuit K ν → ArithCircuit K ν → ArithCircuit K ν
  | mul : ArithCircuit K ν → ArithCircuit K ν → ArithCircuit K ν
  | smul : K → ArithCircuit K ν → ArithCircuit K ν

/-- The polynomial computed by an arithmetic circuit. -/
noncomputable def ArithCircuit.eval {K : Type} [CommRing K] {ν : Type} :
    ArithCircuit K ν → MvPolynomial ν K
  | .const c => MvPolynomial.C c
  | .var v => MvPolynomial.X v
  | .add a b => ArithCircuit.eval a + ArithCircuit.eval b
  | .mul a b => ArithCircuit.eval a * ArithCircuit.eval b
  | .smul c a => MvPolynomial.C c * ArithCircuit.eval a

/-- The size of an arithmetic circuit: the number of its gates. -/
def ArithCircuit.size {K : Type} {ν : Type} : ArithCircuit K ν → ℕ
  | .const _ => 1
  | .var _ => 1
  | .add a b => ArithCircuit.size a + ArithCircuit.size b + 1
  | .mul a b => ArithCircuit.size a + ArithCircuit.size b + 1
  | .smul _ a => ArithCircuit.size a + 1

/-- A size bound $s : \mathbb{N} \to \mathbb{N}$ is polynomially bounded when
$s(n) \le c \cdot n^k + c$ for some constants $c, k$ and all $n$. A family of
polynomials with no polynomially bounded circuit-size bound is exactly a family
requiring superpolynomial-size circuits. -/
def IsPolyBound (s : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n, s n ≤ c * n ^ k + c

end PIT


