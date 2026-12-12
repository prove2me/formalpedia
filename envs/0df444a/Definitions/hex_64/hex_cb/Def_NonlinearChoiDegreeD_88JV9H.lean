-- Prove2me | Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H
-- name    : NonlinearChoiDegreeD_88JV9H
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T14:11:53.145357+00:00
-- url     : https://prove2.me/theorems/64cb17b4-363b-5cab-a87b-b6028c7dafea
-- title:
--   Core Lean 4 Definitions for Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Threshol
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds** (`ARR-2026-1S5Q3AY1B588JV9H`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/NonlinearChoiDegreeD.lean` ([AIRR.SCIENCE record `ARR-2026-1S5Q3AY1B588JV9H`](https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean (definitions)

/-!
# Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases,
# and Cubic Schur-Weyl Thresholds

Standalone zero-Mathlib Lean 4.36.0 formalization accompanying:
  Lluis Eriksson, "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity
  Staircases, and Cubic Schur-Weyl Thresholds" (December 2026).

Contains 22 exported theorems (all 22 axiom-audited in `AuditAxioms.lean`), compiling cleanly
with `lean -DwarningAsError=true`, zero `sorry`, core axioms only.
-/

namespace NonlinearChoiDegreeD

/-! ## Section 1: Universal Degree-d Walsh-Hadamard Parity Annihilation (Theorem 2.1) -/

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Every element of a list of natural numbers is odd (hence >= 1). -/
def allOdd : List Nat → Prop
  | [] => True
  | x :: xs => x % 2 = 1 ∧ allOdd xs

/-- Every element of a list of natural numbers equals 1. -/
def allOne : List Nat → Prop
  | [] => True
  | x :: xs => x = 1 ∧ allOne xs

/-- Exact Z_2^{d-1} Walsh-Hadamard weight for a tuple `p : List (Fin d)` of length `d`:
    sum over bitmasks `mask in 0 .. 2^(d-1) - 1` of
    `(prod_{t=1}^{d-1} eps_t^(count(t, p) + 1))`. -/
def bitSign (mask : Nat) (bit : Nat) : Int :=
  if (mask / (2 ^ bit)) % 2 = 0 then 1 else -1

def countEq (val : Nat) (p : List Nat) : Nat :=
  p.foldl (fun acc x => if x = val then acc + 1 else acc) 0

def whWeight (d : Nat) (p : List Nat) : Int :=
  (List.range (2 ^ (d - 1))).foldl (fun acc mask =>
    let term : Int := (List.range (d - 1)).foldl (fun prod t =>
      let s := bitSign mask t
      let cnt := countEq (t + 1) p
      let factor : Int := if (cnt + 1) % 2 = 0 then 1 else s
      prod * factor) 1
    acc + term) 0

def isPerm (d : Nat) (p : List Nat) : Bool :=
  (List.range d).all (fun v => countEq v p == 1)

/-! ## Section 2: Universal Degree-d 2-Positivity Operator Inequality (Theorem 3.1) -/

/-- Exact `Z[sqrt(3)]` arithmetic `(a, b) ↦ a + b*sqrt(3)` for the sharp `d = 2, n = 2`
    2-positivity extremizer `A = C = diag(1, 3)`, `B = [[0, sqrt(3)], [-sqrt(3), 0]]`
    (Theorem 3.1(a)). -/
def z3Add (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def z3Mul (x y : Int × Int) : Int × Int := (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Explicit 2x4 Gram factor `V` in `Z[sqrt(3)]` with rows `(1, 0, 0, sqrt(3))` and `(0, sqrt(3), -1, 0)`
    whose Gram matrix `M = V^T V` is manifestly PSD and equals `[[A, B], [B^T, C]]`. -/
def extV (r : Fin 2) (c : Fin 4) : Int × Int :=
  match r.val, c.val with
  | 0, 0 => (1, 0)  | 0, 3 => (0, 1)
  | 1, 1 => (0, 1)  | 1, 2 => (-1, 0)
  | _, _ => (0, 0)

def extM (i j : Fin 4) : Int × Int :=
  z3Add (z3Mul (extV ⟨0, by decide⟩ i) (extV ⟨0, by decide⟩ j))
        (z3Mul (extV ⟨1, by decide⟩ i) (extV ⟨1, by decide⟩ j))

def extBlockMul (bRow bCol : Fin 2) (i j : Fin 2) : Int × Int :=
  let r0 := bRow.val * 2
  let c0 := bCol.val * 2
  let row := fun k : Fin 2 => extM ⟨r0 + i.val, by omega⟩ ⟨c0 + k.val, by omega⟩
  let col := fun k : Fin 2 => extM ⟨r0 + k.val, by omega⟩ ⟨c0 + j.val, by omega⟩
  z3Add (z3Mul (row ⟨0, by decide⟩) (col ⟨0, by decide⟩))
        (z3Mul (row ⟨1, by decide⟩) (col ⟨1, by decide⟩))

/-! ## Section 3: Exact Universal Lower Staircase & k=3 Anomaly Witness (Theorem 4.1) -/

/-- Exact integer 3-block witness (`n = 2, k = 3, r = 2`) proving unconditionally that
    `c_3^+(n) >= 37471253 / 130879702 > 2/7 > 1/4` for EVERY `n >= 2` (the k=3 anomaly!). -/
def k3V (j p a : Fin 3) : Int :=
  match j.val, p.val, a.val with
  | 0, 0, 0 => -27 | 0, 0, 1 => -8  | 0, 1, 0 => 17  | 0, 1, 1 => -18
  | 1, 0, 0 => 13  | 1, 0, 1 => -13 | 1, 1, 0 => 33  | 1, 1, 1 => 7
  | 2, 0, 0 => 1   | 2, 0, 1 => -17 | 2, 1, 0 => -45 | 2, 1, 1 => -1
  | _, _, _ => 0

def k3W (j a : Fin 3) : Int :=
  match j.val, a.val with
  | 0, 0 => -2 | 0, 1 => 32
  | 1, 0 => 5  | 1, 1 => 36
  | 2, 0 => -1 | 2, 1 => -24
  | _, _ => 0

def k3X (i j a b : Fin 3) : Int :=
  k3V i ⟨0, by decide⟩ a * k3V j ⟨0, by decide⟩ b +
  k3V i ⟨1, by decide⟩ a * k3V j ⟨1, by decide⟩ b

def k3QuadNum : Int :=
  (List.finRange 3).foldl (fun acc1 i =>
    (List.finRange 3).foldl (fun acc2 j =>
      let x00 := k3X i j ⟨0, by decide⟩ ⟨0, by decide⟩
      let x01 := k3X i j ⟨0, by decide⟩ ⟨1, by decide⟩
      let x10 := k3X i j ⟨1, by decide⟩ ⟨0, by decide⟩
      let x11 := k3X i j ⟨1, by decide⟩ ⟨1, by decide⟩
      let y00 := x00 * x00 + x01 * x10
      let y01 := x00 * x01 + x01 * x11
      let y10 := x10 * x00 + x11 * x10
      let y11 := x10 * x01 + x11 * x11
      let wi0 := k3W i ⟨0, by decide⟩
      let wi1 := k3W i ⟨1, by decide⟩
      let wj0 := k3W j ⟨0, by decide⟩
      let wj1 := k3W j ⟨1, by decide⟩
      acc2 + wi0 * (y00 * wj0 + y01 * wj1) + wi1 * (y10 * wj0 + y11 * wj1)) acc1) 0

def k3QuadDen : Int :=
  (List.finRange 3).foldl (fun acc1 i =>
    (List.finRange 3).foldl (fun acc2 j =>
      let tr := k3X i j ⟨0, by decide⟩ ⟨0, by decide⟩ + k3X i j ⟨1, by decide⟩ ⟨1, by decide⟩
      let ww := k3W i ⟨0, by decide⟩ * k3W j ⟨0, by decide⟩ +
                k3W i ⟨1, by decide⟩ * k3W j ⟨1, by decide⟩
      acc2 + tr * tr * ww) acc1) 0

/-! ## Section 4: Witt Isotropic Non-Attainment & Barrier Bounds (Theorem 5.1) -/

/-! ## Section 5: Exact All-n Cubic C[S_3] Choi-Weyl Spectrum of X -> X^3 (Theorem 6.1) -/

/-- Exact 16x16 integer matrix `M := 6 * C(tilde{F}_3)` for `X -> X^3` at `n = 2`:
    entries `(a, c, e, al) -> a*8 + c*4 + e*2 + al` summed over all 6 permutations of `S_3`. -/
def cubicPermHit (a b c d e f al be : Nat) : Int :=
  let h1 : Int := if b = c ∧ d = e ∧ al = a ∧ be = f then 1 else 0
  let h2 : Int := if b = e ∧ f = c ∧ al = a ∧ be = d then 1 else 0
  let h3 : Int := if d = a ∧ b = e ∧ al = c ∧ be = f then 1 else 0
  let h4 : Int := if d = e ∧ f = a ∧ al = c ∧ be = b then 1 else 0
  let h5 : Int := if f = a ∧ b = c ∧ al = e ∧ be = d then 1 else 0
  let h6 : Int := if f = c ∧ d = a ∧ al = e ∧ be = b then 1 else 0
  h1 + h2 + h3 + h4 + h5 + h6

def cubicC3N2 (r c : Fin 16) : Int :=
  let a  := r.val / 8
  let c1 := (r.val / 4) % 2
  let e  := (r.val / 2) % 2
  let al := r.val % 2
  let b  := c.val / 8
  let d  := (c.val / 4) % 2
  let f  := (c.val / 2) % 2
  let be := c.val % 2
  cubicPermHit a b c1 d e f al be

def mat16Mul (A B : Fin 16 → Fin 16 → Int) (r c : Fin 16) : Int :=
  (List.finRange 16).foldl (fun acc k => acc + A r k * B k c) 0

def mat16Shift (A : Fin 16 → Fin 16 → Int) (s : Int) (r c : Fin 16) : Int :=
  if r = c then A r c + s else A r c

def mat16Tr (A : Fin 16 → Fin 16 → Int) : Int :=
  (List.finRange 16).foldl (fun acc i => acc + A i i) 0

/-! ## Section 6: S_3-Bipartition Entanglement Shattering Certificate (Theorem 6.1(c)) -/

/-- Exact integer-scaled orthogonal basis of `E_{-1/2} = ker(C(tilde{F}_3) + (1/2) I_16)` at `n = 2`:
    `eHalfV1 = 2 * v_1` (`||eHalfV1||^2 = 4`) and `eHalfV2 = 2*sqrt(3) * v_2` (`||eHalfV2||^2 = 12`). -/
def eHalfV1 (i : Fin 16) : Int :=
  match i.val with
  | 4 => -1 | 7 => -1 | 8 => 1 | 11 => 1
  | _ => 0

def eHalfV2 (i : Fin 16) : Int :=
  match i.val with
  | 2 => -2 | 4 => 1 | 7 => -1 | 8 => 1 | 11 => -1 | 13 => 2
  | _ => 0

def vec16Dot (u v : Fin 16 → Int) : Int :=
  (List.finRange 16).foldl (fun acc i => acc + u i * v i) 0

def mat16Vec (A : Fin 16 → Fin 16 → Int) (v : Fin 16 → Int) (r : Fin 16) : Int :=
  (List.finRange 16).foldl (fun acc k => acc + A r k * v k) 0

/-- Cyclic 3-cycle `U_cyc` permuting input slots `(a0, a1, a2, al) ↦ (a1, a2, a0, al)` on `(C^2)^{otimes 4}`. -/
def applyCyc16 (v : Fin 16 → Int) (i : Fin 16) : Int :=
  let a0 := i.val / 8
  let a1 := (i.val / 4) % 2
  let a2 := (i.val / 2) % 2
  let al := i.val % 2
  -- U_cyc sends basis vector (b0,b1,b2,al) -> (b1,b2,b0,al), so (U_cyc v)_{a0,a1,a2,al} = v_{a2,a0,a1,al}
  let src := a2 * 8 + a0 * 4 + a1 * 2 + al
  v ⟨src, by omega⟩

/-- Balanced `(12|34)` 4x4 flattenings `A1 = 2 * M_1` and `A2 = 2*sqrt(3) * M_2`. -/
def mat4Bip (v : Fin 16 → Int) (r c : Fin 4) : Int :=
  v ⟨r.val * 4 + c.val, by omega⟩

def mat4Mul (A B : Fin 4 → Fin 4 → Int) (r c : Fin 4) : Int :=
  (List.finRange 4).foldl (fun acc k => acc + A r k * B k c) 0

def mat4Trans (A : Fin 4 → Fin 4 → Int) (r c : Fin 4) : Int := A c r

def mat4Tr (A : Fin 4 → Fin 4 → Int) : Int :=
  (List.finRange 4).foldl (fun acc i => acc + A i i) 0

end NonlinearChoiDegreeD


