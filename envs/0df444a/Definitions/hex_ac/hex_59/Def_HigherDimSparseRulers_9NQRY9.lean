-- Prove2me | Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9
-- name    : HigherDimSparseRulers_9NQRY9
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T16:36:03.532716+00:00
-- url     : https://prove2.me/theorems/ac594d4b-e2d4-5d86-a6c0-60e9294f32f3
-- title:
--   Core Lean 4 Definitions for Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, an
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases** (`ARR-2026-4XQ0BJWKA39NQRY9`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HigherDimSparseRulers.lean` ([AIRR.SCIENCE record `ARR-2026-4XQ0BJWKA39NQRY9`](https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean (definitions)

/-!
# Higher-Dimensional Restricted Sparse Rulers, Exact Asymptotic Scaling,
  Strict Non-Tensorizability (c₂ < c₁²), and Unrestricted Difference Bases

Standalone Lean 4.36.0 formalization (0 `sorry`, standard kernel axioms only).
All numerical certificates are checked inside the Lean 4 kernel by pure `decide` / `rfl`
(NO `native_decide`, NO `Lean.ofReduceBool`, NO floating-point arithmetic).
-/

namespace HigherDimSparseRulers

/-! ## 1. Bilinear Cell-Minimum Theorem (Exact Rational / Integer Form) -/

/-! ## 2. Universal Face-Corner + Bulk Construction in Arbitrary Dimension d ≥ 1 -/

/-- Given any lag vector `t ∈ (0, q) × (-q, q)^(d-1)` (in integer scale `q`),
the unique matching face corner `v ∈ {0} × {0, q}^(d-1)` places `v + t` strictly
inside `(0, q)^d`. This certifies that the cross-term of `μ_d^face` has density `1`
on every orthant of `(-1, 1)^d`. -/
def faceCorner (q : Int) (t : Nat → Int) (j : Nat) : Int :=
  if j = 0 then 0 else if 0 ≤ t j then 0 else q

/-! ## 3. Universal Exponential Non-Tensorizability for Every Fixed Block Dimension k -/

/-! ## 4. Marginal Projection Monotonicity -/

/-! ## 5. d-Dimensional Anchor-Cube Repair Lemma (Every Dimension d ≥ 1) -/

/-! ## 6. Unrestricted Difference-Basis Converse -/

/-! ## 7. Quantitative 1D Endpoint-Atom Exclusion Bound -/

/-! ## 8. NATIVE LEAN 4 KERNEL PROOF OF STRICT 2D NON-TENSORIZABILITY (c₂ < c₁²) -/

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Full `16 × 16` exact integer density grid (`scale = 100`, `c_atom = 37/100`). -/
def grid16 : List (List Nat) := [
  [271, 155, 89, 44, 9, 0, 0, 0, 0, 0, 0, 9, 44, 89, 155, 271],
  [271, 163, 101, 59, 28, 1, 0, 0, 0, 0, 1, 28, 59, 101, 163, 271],
  [271, 171, 113, 75, 46, 22, 1, 0, 0, 1, 22, 46, 75, 113, 171, 271],
  [271, 178, 125, 90, 64, 43, 25, 7, 7, 25, 43, 64, 90, 125, 178, 271],
  [271, 186, 137, 106, 82, 64, 48, 33, 33, 48, 64, 82, 106, 137, 186, 271],
  [271, 194, 150, 121, 100, 85, 72, 59, 59, 72, 85, 100, 121, 150, 194, 271],
  [271, 201, 162, 136, 118, 105, 95, 85, 85, 95, 105, 118, 136, 162, 201, 271],
  [271, 209, 174, 151, 136, 125, 117, 110, 110, 117, 125, 136, 151, 174, 209, 271],
  [271, 217, 186, 166, 154, 145, 139, 134, 134, 139, 145, 154, 166, 186, 217, 271],
  [271, 224, 198, 182, 171, 165, 161, 158, 158, 161, 165, 171, 182, 198, 224, 271],
  [271, 232, 210, 197, 188, 184, 181, 180, 180, 181, 184, 188, 197, 210, 232, 271],
  [271, 240, 222, 212, 205, 202, 201, 201, 201, 201, 202, 205, 212, 222, 240, 271],
  [271, 248, 234, 227, 222, 220, 220, 220, 220, 220, 220, 222, 227, 234, 248, 271],
  [271, 255, 247, 241, 239, 238, 238, 238, 238, 238, 238, 239, 241, 247, 255, 271],
  [271, 263, 259, 256, 255, 255, 255, 255, 255, 255, 255, 255, 256, 259, 263, 271],
  [271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271]
]

def m16 : Nat := 16
def scale16 : Nat := 100
def cNum16 : Nat := 37
def cDen16 : Nat := 100
def D16 : Nat := cDen16 * m16 * m16 * scale16 * scale16
def cMult16 : Nat := cNum16 * m16 * m16 * scale16
def floorNum16 : Nat := 256224200

/-- Pure structural inner product of two lists (O(n) kernel reduction, zero indexing). -/
def dotList : List Nat → List Nat → Nat → Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, y :: ys, acc => dotList xs ys (acc + x * y)

/-- Sum of `dotList r1 (r2.drop d2)` over paired rows `(r1, r2)` shifted by `d1`. -/
def sumPairedRows (d2 : Nat) : List (List Nat) → List (List Nat) → Nat → Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | r1 :: rs1, r2 :: rs2, acc => sumPairedRows d2 rs1 rs2 (dotList r1 (r2.drop d2) acc)

/-- Exact integer 2D autocorrelation `S(d1, d2) = ∑_{i < 16-d1} ∑_{j < 16-d2} F(i,j) F(i+d1,j+d2)`. -/
def auto16 (d1 d2 : Nat) : Nat :=
  sumPairedRows d2 grid16 (grid16.drop d1) 0

/-- Compute the entire `17 × 17` autocorrelation table ONCE inside the kernel! -/
def autoRow16 (d1 : Nat) : List Nat :=
  let shifted := grid16.drop d1
  (List.range 17).map (fun d2 => sumPairedRows d2 grid16 shifted 0)

def autoTable16 : List (List Nat) :=
  (List.range 17).map autoRow16

/-- Check two adjacent autocorrelation rows `r0, r1` against density row `frow` for all 16 cells. -/
def checkCellsInRow : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | fval :: fs, b00 :: b01 :: r0, b10 :: b11 :: r1 =>
    let bmin := Nat.min (Nat.min b00 b10) (Nat.min b01 b11)
    (decide (floorNum16 ≤ cMult16 * fval + cDen16 * bmin)) &&
      checkCellsInRow fs (b01 :: r0) (b11 :: r1)
  | _, _, _ => false

def checkAllRows : List (List Nat) → List (List Nat) → Bool
  | [], _ => true
  | frow :: frest, s0 :: s1 :: srest =>
    checkCellsInRow frow s0 s1 && checkAllRows frest (s1 :: srest)
  | _, _ => false

def sumList : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumList xs (acc + x)

def sumGrid : List (List Nat) → Nat → Nat
  | [], acc => acc
  | r :: rs, acc => sumGrid rs (sumList r acc)

def massNum16 : Nat := 2 * cNum16 * m16 * m16 * scale16 + cDen16 * sumGrid grid16 0
def massDen16 : Nat := cDen16 * m16 * m16 * scale16

/-! ## 9. Cubic Bernstein Lower-Bound Theorem (Foundation of 2D Bicubic & 3D Tricubic Certs) -/

/-! ## 10. Universal Leech–Fourier Barrier in Arbitrary Dimension d ≥ 1 -/

end HigherDimSparseRulers


