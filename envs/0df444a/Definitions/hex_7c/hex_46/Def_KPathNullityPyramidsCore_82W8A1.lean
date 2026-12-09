-- Prove2me | Definitions.hex_7c.hex_46.Def_KPathNullityPyramidsCore_82W8A1
-- name    : KPathNullityPyramidsCore_82W8A1
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T20:10:34.379133+00:00
-- url     : https://prove2.me/theorems/7c46893a-f778-5fc0-a401-97a138a21de4
-- title:
--   Core Lean 4 Definitions for Universal Cauchy-Binet Toeplitz Reduction, Odd-k Unimodular Periodicity, Alternating-Comb Nullity Pyramids, and Cyclic S
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Cauchy-Binet Toeplitz Reduction, Odd-k Unimodular Periodicity, Alternating-Comb Nullity Pyramids, and Cyclic Smith Normal Form of k-Path Distance Matrices D(P_n^k)** (`ARR-2026-7330ZWVEDQ82W8A1`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/KPathNullityPyramidsCore.lean` ([AIRR.SCIENCE record `ARR-2026-7330ZWVEDQ82W8A1`](https://airr.science/papers/ARR-2026-7330ZWVEDQ82W8A1/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Cauchy-Binet Toeplitz Reduction, Odd-k Unimodular Periodicity, Alternating-Comb Nullity Pyramids, and Cyclic Smith Normal Form of k-Path Distance Matr", AIRR.SCIENCE record ARR-2026-7330ZWVEDQ82W8A1, https://airr.science/papers/ARR-2026-7330ZWVEDQ82W8A1/ â€” src/lean/KPathNullityPyramidsCore.lean (definitions)

/-!
# KPathNullityPyramidsCore.lean

Strictly constructive, Mathlib-free Lean 4.36.0 formalization of the exact algebraic
and combinatorial identities underlying Frontier F76 (`ARR-2026-7330ZWVEDQ82W8A1`):
1. Universal ceiling-complement identity `⌈A/k⌉ + ⌈B/k⌉ = Q + 1` for all
   `k ≥ 1`, `A, B ≥ 0` with `A + B = k * Q + 1` (the core telescoping step of
   Theorem 3's universal alternating-comb nullity pyramids).
2. Universal entrywise verification of the lag-`k` Toeplitz core
   `U_m^(k) * V_m^(k) = T_m^(k)` for all `k ≥ 1`, `i, j : Nat` (Theorem 1).
3. Universal `2x2` / `3x3` unimodular Smith Normal Form elimination identities
   for all 12 residue classes of `E_n^(3) + 2t e_0 e_0^T` (proving universal
   cyclic SNF and exact singular SNF of `D(P_n^3)` for ALL `t : Nat` in Theorem 4).
4. Kernel-decided (`0` axioms) exact certificates of `T_12^(3) * y_3 = 1_12`,
   `T_40^(5) * y_5 = 1_40`, `M_12^(3) = I_2`, `M_40^(5) = I_4`, and
   universal alternating-comb constant/alternating images for `k = 3, 4, 5, 6`.

Every theorem uses ZERO `Classical.choice`, ZERO `sorryAx`, and ZERO
`Lean.ofReduceBool` (verified via `#print axioms` under `-DwarningAsError=true`).
-/

namespace KPathNullityPyramids

def eqInt (a b : Int) : Bool := decide (a = b)

/-! ## Section 1: Universal Ceiling-Complement Identity (`⌈A/k⌉ + ⌈B/k⌉ = Q + 1`) -/

/-! ## Section 2: Universal Entrywise Cauchy-Binet Factorization `U_m^(k) * V_m^(k) = T_m^(k)` -/

/-! ## Section 3: Universal `P_n^3` Determinant Identities Across All 12 Residue Classes -/

/-! ## Section 4: Kernel-Decided Finite Certificates (`0` Axioms) -/

def dPk (k a b : Nat) : Int :=
  let dist := if a ≥ b then a - b else b - a
  (((dist + k - 1) / k : Nat) : Int)

def ykEntry (k idx : Nat) : Int :=
  let h := k - 1
  let L := 2 * k * h
  let pos := if idx < k * h then idx else L - 1 - idx
  let b := pos / h
  let j := pos % h
  if b ≥ 1 && b ≤ h && j < b then
    if (b - 1 - j) % 2 == 0 then 1 else -1
  else 0

def checkYkSolution (k : Nat) : Bool :=
  let h := k - 1
  let L := 2 * k * h
  let sumAll := (List.range L).foldl (fun acc j => acc + ykEntry k j) 0
  let rowOk := (List.range L).all fun i =>
    let rowSum := (List.range L).foldl (fun acc j =>
      let dist := if i ≥ j then i - j else j - i
      let coeff : Int := if i == j then 2 else if dist < k then 1 else 0
      acc + coeff * ykEntry k j
    ) 0
    eqInt rowSum 1
  rowOk && eqInt sumAll (h : Int)

def checkCauchyBinetId (k : Nat) : Bool :=
  let h := k - 1
  let L := 2 * k * h
  (List.range h).all fun a =>
    (List.range h).all fun c =>
      let sumVal := (List.range (2 * k + 1)).foldl (fun acc r =>
        let idx := L + a - r * h
        let rem := idx % k
        let kv : Int := if rem == c then 1 else if rem == h then -1 else 0
        acc + (if r % 2 == 0 then kv else -kv)
      ) 0
      eqInt sumVal (if a == c then 1 else 0)

def checkCombImage (k : Nat) : Bool :=
  let h := k - 1
  let m := if k % 2 == 1 then 2 * k - 1 else k - 1
  let nPeak := m * h + 1
  (List.range (h + 1)).all fun a =>
    (List.range nPeak).all fun i =>
      let val := (List.range m).foldl (fun acc j =>
        let term := dPk k i (a + j * h)
        acc + (if j % 2 == 0 then term else -term)
      ) 0
      let exp : Int :=
        if k % 2 == 1 then (h : Int)
        else if (if i ≥ a then i - a else a - i) % 2 == 0 then ((k / 2 - 1 : Nat) : Int)
        else ((k / 2 : Nat) : Int)
      eqInt val exp

/-! ## Exhaustive Constructive Axiom Audit -/

end KPathNullityPyramids


