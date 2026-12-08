-- Prove2me | Definitions.hex_d7.hex_d2.Def_QMACollapse_Crypto
-- name    : QMACollapse_Crypto
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:58.412609+00:00
-- url     : https://prove2.me/theorems/d7d22c2b-8b2e-54b0-895f-7a01fdfdf546
-- title:
--   Quantum-secure one-way functions, pseudorandom functions (Definition 2.3) and collapsing hash functions
-- statement:
--   **One-way functions (§2, p. 8).** $F$ is a quantum-secure one-way function if it is computable in polynomial time and every non-uniform QPT inverter with quantum advice, given $F(x)$ for uniform $x\in\{0,1\}^\lambda$, outputs a preimage of $F(x)$ with negligible probability. "Assuming one-way functions" means such an $F$ exists.
--
--   **Definition 2.3 (p. 10).** A keyed function $f_k:\{0,1\}^{\tau(\lambda)}\to\{0,1\}^{\ell(\lambda)}$, $k\in\{0,1\}^\lambda$, is pseudorandom if it is computable in polynomial time and for every target sequence $x^*=x^*(\lambda)$,
--   $$(\{f_k(x)\}_{x\ne x^*},f_k(x^*))\approx_c(\{f_k(x)\}_{x\ne x^*},y^*)$$
--   for independent uniform $k$ and $y^*\in\{0,1\}^{\ell}$, the non-target entries listed in the same fixed order on both sides, against non-uniform QPT distinguishers with quantum advice.
--
--   **Collapsing hash functions (§2, p. 8, [Unr16]).** A keyed hash family $h_k:\{0,1\}^{\mathrm{in}(\lambda)}\to\{0,1\}^{\mathrm{out}(\lambda)}$ with polynomial lengths and $\mathrm{out}<\mathrm{in}$ (compressing), computable in polynomial time, is collapsing if for every non-uniform QPT adversary that prepares a register $X$ (and a workspace) from the key, the challenger measures $h_k(X)$, obtaining $y$, and either stops or additionally measures $X$; the adversary then gets $y$ and its whole workspace and outputs a bit; the two experiments' output probabilities differ negligibly. "Assuming collapsing hash functions" means such a family exists.
--
--   **Formalization Note** The PRF requirement includes efficient evaluation (a keyed function in the cryptographic sense). The collapsing game measures the hash value inside the challenger (Unruh's game with the validity condition built in).
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, §2, p. 8; §2.3, pp. 9–10 (Definition 2.3)

import Mathlib
import Definitions.hex_65.hex_e4.Def_QMACollapse_Registers

set_option autoImplicit false

/-!
# Quantum-secure one-way functions, pseudorandom functions (Definition 2.3), collapsing hashes

Bartusek–Malavolta, arXiv:2609.35633v1, §2 (p. 8: collapsing hash functions in the sense of
[Unr16], quantum security of OWFs and PRFs) and §2.3 (pp. 9–10, Definition 2.3).

Every security notion quantifies over non-uniform QPT adversaries with quantum advice (`QAlg`,
`IsQPTAlg`), with the negligible function depending on the adversary (§2).
-/

noncomputable section

namespace QMACollapse

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable)

/-! ### One-way functions -/

/-- The probability that `A`, given `F(x)` for uniform `x ∈ {0,1}^λ`, outputs a preimage of
`F(x)`. -/
def invertProb (F : Str → Str) (A : QAlg) (lam : ℕ) : ℝ :=
  avg fun x : Basis lam => ∑ z : Basis A.outW.length,
    if F (toBits z) = F (toBits x) then A.prob (F (toBits x)) (toBits z) else 0

/-- A quantum-secure one-way function (§2): computable in polynomial time, and every non-uniform
QPT inverter with quantum advice succeeds with negligible probability. -/
def IsOneWay (F : Str → Str) : Prop :=
  PolyTimeComputable F ∧ ∀ A : ℕ → QAlg, IsQPTAlg A → Negligible fun lam => invertProb F (A lam) lam

/-- "Assuming (quantum-secure) one-way functions". -/
def OWFExists : Prop := ∃ F : Str → Str, IsOneWay F

/-! ### Pseudorandom functions (Definition 2.3) -/

/-- A keyed function `f_k : {0,1}^{τ(λ)} → {0,1}^{ℓ(λ)}`, `k ∈ {0,1}^λ` (§2.3: `τ = log T`,
`ℓ = 2n`). -/
abbrev KeyedFn (τ ℓ : ℕ → ℕ) := (lam : ℕ) → Basis lam → Basis (τ lam) → Basis (ℓ lam)

/-- A fixed listing of `{0,1}^τ` (any fixed order serves: Definition 2.3 lists the non-target
entries "in the same fixed order on both sides"). -/
def domainList (τ : ℕ) : List (Basis τ) := (Finset.univ : Finset (Basis τ)).toList

/-- The non-target entries `{f_k(x)}_{x ≠ x*}` of the table, concatenated in the fixed order. -/
def tableExcept {τ ℓ : ℕ → ℕ} (f : KeyedFn τ ℓ) (lam : ℕ) (k : Basis lam) (xs : Basis (τ lam)) :
    Str :=
  ((domainList (τ lam)).filter (· ≠ xs)).flatMap fun t => toBits (f lam k t)

/-- `f` is efficiently computable: one polynomial-time machine maps `(1^λ, k, t)` to `f_k(t)`. -/
def KeyedFn.Efficient {τ ℓ : ℕ → ℕ} (f : KeyedFn τ ℓ) : Prop :=
  ∃ F : Str → Str, PolyTimeComputable F ∧
    ∀ lam k t, F (inputCode lam (toBits k ++ toBits t)) = toBits (f lam k t)

/-- **Definition 2.3** (pseudorandomness), with efficient evaluation: for every target sequence
`x* = x*(λ)`, `({f_k(x)}_{x≠x*}, f_k(x*)) ≈c ({f_k(x)}_{x≠x*}, y*)` for independent uniform
`k ∈ {0,1}^λ` and `y* ∈ {0,1}^{ℓ(λ)}`, against non-uniform QPT distinguishers with quantum advice
(output `1` = accept). -/
def IsPRF {τ ℓ : ℕ → ℕ} (f : KeyedFn τ ℓ) : Prop :=
  f.Efficient ∧ ∀ xs : (lam : ℕ) → Basis (τ lam), ∀ D : ℕ → QAlg, IsQPTAlg D →
    Negligible fun lam =>
      |avg (fun k : Basis lam =>
          (D lam).prob (tableExcept f lam k (xs lam) ++ toBits (f lam k (xs lam))) [true]) -
        avg (fun ky : Basis lam × Basis (ℓ lam) =>
          (D lam).prob (tableExcept f lam ky.1 (xs lam) ++ toBits ky.2) [true])|

/-! ### Collapsing hash functions [Unr16] -/

/-- A keyed hash family `h_k : {0,1}^{inLen(λ)} → {0,1}^{outLen(λ)}`, `k ∈ {0,1}^{keyLen(λ)}`. -/
structure HashFamily where
  /-- Key length. -/
  keyLen : ℕ → ℕ
  /-- Input length. -/
  inLen : ℕ → ℕ
  /-- Output length. -/
  outLen : ℕ → ℕ
  /-- The function. -/
  h : (lam : ℕ) → Basis (keyLen lam) → Basis (inLen lam) → Basis (outLen lam)

/-- An adversary in the collapsing game at one security parameter: from its advice it writes the
key into `keyW` and applies `circ1`; its wires `xW` are the input register `X`; the challenger
measures `h_k(X)` (obtaining `y`) and, in the second experiment, also `X`; the adversary then
receives `y` in `yW`, applies `circ2` and outputs the measured value of `out`. -/
structure CollapseAdv (inLen : ℕ) where
  /-- Qubits. -/
  n : ℕ
  /-- Advice. -/
  advice : Matrix (Basis n) (Basis n) ℂ
  /-- Key wires. -/
  keyW : List (Fin n)
  /-- First circuit. -/
  circ1 : Circ n
  /-- The input register. -/
  xW : Fin inLen ↪ Fin n
  /-- Wires receiving the measured hash value. -/
  yW : List (Fin n)
  /-- Second circuit. -/
  circ2 : Circ n
  /-- Output wire. -/
  out : Fin n

/-- The probability that the adversary outputs `1` in the collapsing game: `measX = false`
measures only `h_k(X)`, `measX = true` measures `X` as well. -/
def collapseProb (H : HashFamily) (lam : ℕ) (A : CollapseAdv (H.inLen lam)) (measX : Bool) : ℝ :=
  avg fun k : Basis (H.keyLen lam) =>
    let ρ1 := conjM (circuitMatrix A.circ1 * loadX A.keyW (toBits k)) A.advice
    let inX : Basis A.n → Basis (H.inLen lam) := fun z => z ∘ A.xW
    ∑ y : Basis (H.outLen lam),
      let branch : Matrix (Basis A.n) (Basis A.n) ℂ :=
        if measX then
          ∑ x : Basis (H.inLen lam), if H.h lam k x = y then
            conjM (Matrix.diagonal fun z => if inX z = x then 1 else 0) ρ1 else 0
        else conjM (Matrix.diagonal fun z => if H.h lam k (inX z) = y then 1 else 0) ρ1
      ((outcomeProj [A.out] [true] *
        conjM (circuitMatrix A.circ2 * loadX A.yW (toBits y)) branch).trace).re

/-- A non-uniform QPT collapsing adversary. -/
def IsQPTCollapseAdv {inLen : ℕ → ℕ} (A : (lam : ℕ) → CollapseAdv (inLen lam)) : Prop :=
  (∀ lam, IsDensity (A lam).advice) ∧
    PolyBound fun lam => (A lam).n + (A lam).circ1.length + (A lam).circ2.length

/-- A compressing collapsing hash family [Unr16] (§2): polynomial lengths, output shorter than
input, polynomial-time evaluation, and for every non-uniform QPT adversary, additionally measuring
the input after the hash value has been measured changes its output distribution negligibly
(even given the rest of its workspace). -/
def HashFamily.IsCollapsing (H : HashFamily) : Prop :=
  PolyBound H.keyLen ∧ PolyBound H.inLen ∧ (∀ lam, H.outLen lam < H.inLen lam) ∧
    (∃ F : Str → Str, PolyTimeComputable F ∧
      ∀ lam k x, F (inputCode lam (toBits k ++ toBits x)) = toBits (H.h lam k x)) ∧
    ∀ A : (lam : ℕ) → CollapseAdv (H.inLen lam), IsQPTCollapseAdv A →
      Negligible fun lam => |collapseProb H lam (A lam) false - collapseProb H lam (A lam) true|

/-- "Assuming collapsing hash functions". -/
def CollapsingHashExists : Prop := ∃ H : HashFamily, H.IsCollapsing

end QMACollapse

end


