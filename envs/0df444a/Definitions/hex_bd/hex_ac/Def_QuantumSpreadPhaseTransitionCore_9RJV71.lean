-- Prove2me | Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71
-- name    : QuantumSpreadPhaseTransitionCore_9RJV71
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T10:01:41.517211+00:00
-- url     : https://prove2.me/theorems/bdac30c8-5752-545c-8815-7a9519b6d1b8
-- title:
--   Core Lean 4 Definitions for Quantum Spectral Spread Phase Transition ((2/sqrt(3))n -> sqrt(2)n), Bipartite Persistence, and Quaternionic Exactness o
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Quantum Spectral Spread Phase Transition ((2/sqrt(3))n -> sqrt(2)n), Bipartite Persistence, and Quaternionic Exactness on Turan Blowups Across R, C, H** (`ARR-2026-4R1WQXW64A9RJV71`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuantumSpreadPhaseTransitionCore.lean` ([AIRR.SCIENCE record `ARR-2026-4R1WQXW64A9RJV71`](https://airr.science/papers/ARR-2026-4R1WQXW64A9RJV71/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Spectral Spread Phase Transition ((2/sqrt(3))n -> sqrt(2)n), Bipartite Persistence, and Quaternionic Exactness on Turan Blowups Across R, C, H", AIRR.SCIENCE record ARR-2026-4R1WQXW64A9RJV71, https://airr.science/papers/ARR-2026-4R1WQXW64A9RJV71/ â€” src/lean/QuantumSpreadPhaseTransitionCore.lean (definitions)

/-
  QuantumSpreadPhaseTransitionCore.lean
  Frontier F65 (ARR-2026-4R1WQXW64A9RJV71) — Standalone Constructive Lean 4.36.0 Core.
  Zero Mathlib dependencies; compiles under `lean -DwarningAsError=true`;
  strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.

  Scope:
  - Theorems 1–4 formalize the extracted scalar algebraic identities underlying Theorems 1.1–1.3:
      * Thm 1: Bipartite persistence `4ab <= (a+b)^2`, general-graph phase transition
               `3*(2n^2 - 4n + 3) > 4n^2` for all `n >= 6`, and tight additive pinning
               `sqrt(2)*n - sqrt(2) < sqrt(2n^2 - 4n + 3)` and `sqrt(2n^2 - 2n) < sqrt(2)*n - 1/sqrt(2)`.
      * Thm 2: Homogeneous identity `S^4*(p^2 + q^2 + r^2) <= 2*S^6 + p^2*q^2*r^2` for `0 <= p, q, r <= S`,
               establishing `c_0 + c_1^2 / 16 >= 1` for every complex unit-modulus connection on `K_4`.
      * Thm 3: Strict negativity of the asymmetric `delta^2` coefficient for `t^2 in [5.8, 6.0]`
               and `delta^2 in [0, 0.1]`, completing the calculus-free proof of `s^C(K_4) = 2 + 2*sqrt(2)`.
      * Thm 4: Exact Turan-Frobenius Kronecker blowup scaling `4 * a^2 * k*(k-1)/2 = 2 * a^2 * k*(k-1)`.
  - Theorems 5–6 formalize finite matrix certificates by definitional `rfl` (`[propext]` only):
      * Thm 5: Exact `Z[i]` matrix `A(K_3, i)` (`A^3 = 3A`, `Tr(A^2) = 6`) and integer quaternion
               tetrahedron matrix `Q4 = sqrt(6) * H_4` (`Q4^3 = 36*Q4`, `Tr(Q4^2) = 72`), certifying
               Turan blowup exactness on `T(3a, 3)` over `C` and `T(4a, 4)` over `H`.
      * Thm 6: Exact `rfl` eigenspace certificates for `J_k - I_k` (`k = 3, 4, 6`) obstructing
               Turan-Frobenius attainment on `T(ka, k)` over `R`, `C`, `H`.
  - Theorem 7 gives zero-axiom `decide` proofs of the exact four-tier maximum spread chains at `n = 4` and `n = 5`.
-/

namespace QuantumSpreadPT

def intEq (x y : Int) : Bool :=
  match x - y with
  | Int.ofNat 0 => true
  | _ => false

def nthD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => nthD xs n d

-- ============================================================================
-- Exact Matrix Certificates for T(3a, 3) over C and T(4a, 4) over H
-- ============================================================================

structure ZG where
  re : Int
  im : Int

def ZG.zero : ZG := ⟨0, 0⟩
def ZG.one  : ZG := ⟨1, 0⟩
def ZG.ii   : ZG := ⟨0, 1⟩
def ZG.mii  : ZG := ⟨0, -1⟩
def ZG.add (a b : ZG) : ZG := ⟨a.re + b.re, a.im + b.im⟩
def ZG.mul (a b : ZG) : ZG := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def ZG.conj (a : ZG) : ZG := ⟨a.re, -a.im⟩
def ZG.normSq (a : ZG) : Int := a.re * a.re + a.im * a.im
def ZG.eq (a b : ZG) : Bool := intEq a.re b.re && intEq a.im b.im

def matMulG (n : Nat) (A B : List (List ZG)) : List (List ZG) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl
        (fun s r => ZG.add s (ZG.mul (nthD (nthD A i []) r ZG.zero) (nthD (nthD B r []) j ZG.zero)))
        ZG.zero

def AK3i : List (List ZG) := [
  [ZG.zero, ZG.one,  ZG.ii],
  [ZG.one,  ZG.zero, ZG.one],
  [ZG.mii,  ZG.one,  ZG.zero]
]

structure ZQ where
  w : Int
  x : Int
  y : Int
  z : Int

def ZQ.zero : ZQ := ⟨0, 0, 0, 0⟩
def ZQ.add (a b : ZQ) : ZQ := ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩
def ZQ.mul (a b : ZQ) : ZQ :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩
def ZQ.conj (a : ZQ) : ZQ := ⟨a.w, -a.x, -a.y, -a.z⟩
def ZQ.normSq (a : ZQ) : Int := a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z
def ZQ.scale (s : Int) (a : ZQ) : ZQ := ⟨s * a.w, s * a.x, s * a.y, s * a.z⟩
def ZQ.eq (a b : ZQ) : Bool :=
  intEq a.w b.w && intEq a.x b.x && intEq a.y b.y && intEq a.z b.z

def matMulQ (n : Nat) (A B : List (List ZQ)) : List (List ZQ) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl
        (fun s r => ZQ.add s (ZQ.mul (nthD (nthD A i []) r ZQ.zero) (nthD (nthD B r []) j ZQ.zero)))
        ZQ.zero

def Q4 : List (List ZQ) := [
  [⟨0, 0, 0, 0⟩, ⟨2, 0, 1, -1⟩, ⟨2, -1, 0, 1⟩, ⟨2, 1, -1, 0⟩],
  [⟨2, 0, -1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨2, 1, 1, 0⟩, ⟨2, -1, 0, -1⟩],
  [⟨2, 1, 0, -1⟩, ⟨2, -1, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 1, 1⟩],
  [⟨2, -1, 1, 0⟩, ⟨2, 1, 0, 1⟩, ⟨2, 0, -1, -1⟩, ⟨0, 0, 0, 0⟩]
]

def checkTuranGenerators : Bool :=
  let ok3Struct := (List.range 3).all fun i =>
    (List.range 3).all fun j =>
      let eij := nthD (nthD AK3i i []) j ZG.zero
      let eji := nthD (nthD AK3i j []) i ZG.zero
      ZG.eq eij (ZG.conj eji) && (if i == j then ZG.eq eij ZG.zero else intEq (ZG.normSq eij) 1)
  let A3_2 := matMulG 3 AK3i AK3i
  let A3_3 := matMulG 3 A3_2 AK3i
  let tr3 := (List.range 3).foldl (fun s i => ZG.add s (nthD (nthD A3_2 i []) i ZG.zero)) ZG.zero
  let ok3Spec := ZG.eq tr3 ⟨6, 0⟩ && (List.range 3).all fun i =>
    (List.range 3).all fun j =>
      let lhs := nthD (nthD A3_3 i []) j ZG.zero
      let rhs := nthD (nthD AK3i i []) j ZG.zero
      intEq lhs.re (3 * rhs.re) && intEq lhs.im (3 * rhs.im)
  let ok4Struct := (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      let eij := nthD (nthD Q4 i []) j ZQ.zero
      let eji := nthD (nthD Q4 j []) i ZQ.zero
      ZQ.eq eij (ZQ.conj eji) && (if i == j then ZQ.eq eij ZQ.zero else intEq (ZQ.normSq eij) 6)
  let Q2 := matMulQ 4 Q4 Q4
  let Q3 := matMulQ 4 Q2 Q4
  let tr4 := (List.range 4).foldl (fun s i => ZQ.add s (nthD (nthD Q2 i []) i ZQ.zero)) ZQ.zero
  let ok4Spec := ZQ.eq tr4 ⟨72, 0, 0, 0⟩ && (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      ZQ.eq (nthD (nthD Q3 i []) j ZQ.zero) (ZQ.scale 36 (nthD (nthD Q4 i []) j ZQ.zero))
  ok3Struct && ok3Spec && ok4Struct && ok4Spec

def checkGramNegEigenspace (r : Nat) : Bool :=
  let G : List (List Int) := (List.range r).map fun i =>
    (List.range r).map fun j => if i == j then 0 else 1
  let ones : List Int := (List.range r).map fun _ => 1
  let posOk := (List.range r).all fun i =>
    let s := (List.range r).foldl (fun acc j => acc + nthD (nthD G i []) j 0 * nthD ones j 0) 0
    intEq s (Int.ofNat (r - 1))
  let negOk := (List.range (r - 1)).all fun k =>
    let v : List Int := (List.range r).map fun j => if j == 0 then 1 else if j == k + 1 then -1 else 0
    (List.range r).all fun i =>
      let s := (List.range r).foldl (fun acc j => acc + nthD (nthD G i []) j 0 * nthD v j 0) 0
      intEq s (-(nthD v i 0))
  posOk && negOk

end QuantumSpreadPT


