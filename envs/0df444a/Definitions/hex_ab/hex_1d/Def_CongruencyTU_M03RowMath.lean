-- Prove2me | Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath
-- name    : CongruencyTU_M03RowMath
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-12-14T02:33:22.720663+00:00
-- url     : https://prove2.me/theorems/ab1d379b-9aac-5a0c-a735-9d1382756047
-- title:
--   Pure-integer algorithmic definitions for totally unimodular RowSolver
-- statement:
--   Defines bounded standard-form and boxed encodings, projection-form ellipsoid cuts, a pure-integer dyadic ellipsoid threshold decision procedure, binary-search and perturbation-based small-data LP kernel, TU Gauss–Jordan row-basis elimination, Tardos variable-fixing elimination loop, and end-to-end RowSolver math.
-- source:
--   Auxiliary definitions for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The definitions and formalization are original to this work.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable

/-! Pure-integer definitions for the Lemma 25 RowSolver mathematical pipeline:
standard-form/box encodings, projection-form ellipsoid cuts, discrete dyadic ellipsoid search,
binary-search / perturbation small-data kernel, TU Gauss-Jordan basis extraction,
Tardos variable-fixing loop, and end-to-end RowSolver math. -/

open Matrix CongruencyTU
set_option autoImplicit false

namespace CongruencyTU.M03

/-- Integer standard-form feasible points: `A *ᵥ z = h`, `z ≥ 0`. -/
def StdFeasible {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℤ) (h : Fin r → ℤ)
    (z : Fin N → ℤ) : Prop :=
  A *ᵥ z = h ∧ 0 ≤ z

/-- An integer minimizer of `w ⬝ᵥ z` over `StdFeasible A h`. -/
def StdMin {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℤ) (h : Fin r → ℤ) (w z : Fin N → ℤ) : Prop :=
  StdFeasible A h z ∧ ∀ y, StdFeasible A h y → w ⬝ᵥ z ≤ w ⬝ᵥ y

/-- Rational boundedness of the standard-form feasible region. -/
def StdBounded {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℤ) (h : Fin r → ℤ) : Prop :=
  ∃ U : ℕ, ∀ z : Fin N → ℚ,
    A.map (fun a : ℤ => (a : ℚ)) *ᵥ z = (fun i => (h i : ℚ)) →
    0 ≤ z → ∀ j, z j ≤ (U : ℚ)

/-- `A` has a nonsingular square submatrix using all `r` rows. -/
def HasRowBasis {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℤ) : Prop :=
  ∃ B : Fin r ↪ Fin N, |(A.submatrix id B).det| = 1

/-- The dimension-dependent perturbation `a j = 2 * (2^n * c j + 2^j)`. -/
def rowPerturb {n : ℕ} (c : Fin n → ℤ) : Fin n → ℤ :=
  fun j => 2 * ((2 : ℤ) ^ n * c j + (2 : ℤ) ^ j.val)

/-- An integer minimizer over `H *ᵥ x ≤ d`. -/
def IsIntMin {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) (d : Fin m → ℤ)
    (u x : Fin n → ℤ) : Prop :=
  H *ᵥ x ≤ d ∧ ∀ y, H *ᵥ y ≤ d → u ⬝ᵥ x ≤ u ⬝ᵥ y

/-- The standard-form matrix `[T | -T | I_k]`. -/
def stdMat {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) :
    Matrix (Fin k) ((Fin n ⊕ Fin n) ⊕ Fin k) ℤ :=
  fromCols (fromCols T (-T)) 1

/-- The boxed matrix with rows `T`, `I`, `-I`. -/
def boxMat {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) :
    Matrix ((Fin k ⊕ Fin n) ⊕ Fin n) (Fin n) ℤ :=
  fromRows (fromRows T 1) (-1)

/-- Boxed right-hand side `(b, U·1, U·1)`. -/
def boxRhs {k n : ℕ} (b : Fin k → ℤ) (U : ℤ) : (Fin k ⊕ Fin n) ⊕ Fin n → ℤ :=
  Sum.elim (Sum.elim b (fun _ => U)) (fun _ => U)

/-- The boxed standard-form matrix `[[T, I_k, 0], [I_n, 0, I_n]]`. -/
def boxStdMat {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) :
    Matrix (Fin k ⊕ Fin n) (Fin n ⊕ (Fin k ⊕ Fin n)) ℤ :=
  fromCols (fromRows T 1) 1

/-- Right-hand side `(b + T(U·1), 2U·1)`. -/
def boxStdRhs {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (U : ℤ) :
    Fin k ⊕ Fin n → ℤ :=
  Sum.elim (b + T *ᵥ (fun _ => U)) (fun _ => 2 * U)

/-- Extended objective `(c, 0, 0)`. -/
def boxStdObj {n k : ℕ} (c : Fin n → ℤ) : Fin n ⊕ (Fin k ⊕ Fin n) → ℤ :=
  Sum.elim c 0

/-- Shifted point `y = x + U·1`. -/
def shiftVec {n : ℕ} (U : ℤ) (x : Fin n → ℤ) : Fin n → ℤ := fun j => x j + U

/-- The standard-form point built from a boxed-feasible `x`. -/
def boxStdVec {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (U : ℤ)
    (x : Fin n → ℤ) : Fin n ⊕ (Fin k ⊕ Fin n) → ℤ :=
  Sum.elim (shiftVec U x)
    (Sum.elim ((b + T *ᵥ (fun _ => U)) - T *ᵥ shiftVec U x) (fun j => U - x j))

abbrev boxRows {k n : ℕ} : Fin k ⊕ Fin n ≃ Fin (k + n) := finSumFinEquiv
abbrev boxCols {k n : ℕ} : Fin n ⊕ (Fin k ⊕ Fin n) ≃ Fin (n + (k + n)) :=
  (Equiv.sumCongr (Equiv.refl _) boxRows).trans finSumFinEquiv

def boxA {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) :=
  (boxStdMat T).submatrix boxRows.symm boxCols.symm
def boxH {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (U : ℤ) :=
  boxStdRhs T b U ∘ boxRows.symm
def boxW {k n : ℕ} (c : Fin n → ℤ) : Fin (n + (k + n)) → ℤ :=
  boxStdObj (k := k) c ∘ boxCols.symm

def encodeBox {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (U : ℤ) (x : Fin n → ℤ) :=
  boxStdVec T b U x ∘ boxCols.symm
def decodeBox {k n : ℕ} (U : ℤ) (z : Fin (n + (k + n)) → ℤ) : Fin n → ℤ :=
  fun j => z (boxCols (Sum.inl j)) - U

abbrev stdRows {r n : ℕ} : (Fin r ⊕ Fin r) ⊕ Fin n ≃ Fin (r + r + n) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- Inequality presentation with rows `-A`, `A`, `-I` in that order. -/
def primalRows {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) :=
  -((stdMat Aᵀ)ᵀ.submatrix stdRows.symm id)

def primalRhs {r : ℕ} (n : ℕ) (h : Fin r → ℤ) : Fin (r + r + n) → ℤ :=
  Sum.elim (Sum.elim (-h) h) 0 ∘ stdRows.symm

namespace Ellipsoid

/-- Projection description of the closed ellipsoid `(p, Q)`. -/
def Inside {ι : Type*} [Fintype ι] (p : ι → ℝ) (Q : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  ∀ a : ι → ℝ, (a ⬝ᵥ (x - p)) ^ 2 ≤ a ⬝ᵥ (Q *ᵥ a)

/-- The normalized normal satisfies `gᵀ Q g = 1`. Use `s = 1 / (d + 1)`. -/
noncomputable def cutShape {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (g : ι → ℝ) (s : ℝ) :
    Matrix ι ι ℝ :=
  ((1 - s) ^ 2 / (1 - 2 * s)) • (Q - (2 * s) • vecMulVec (Q *ᵥ g) (Q *ᵥ g))

/-- Exact central-cut center for normalized normal `g` (`gᵀ Q g = 1`). -/
def cutCenter {ι : Type*} [Fintype ι] (p : ι → ℝ) (Q : Matrix ι ι ℝ) (g : ι → ℝ) (s : ℝ) :
    ι → ℝ :=
  p - s • (Q *ᵥ g)

end Ellipsoid

namespace EllipsoidAlgo

def costL1 {d : ℕ} (u : Fin d → ℤ) : ℕ := ∑ j : Fin d, (u j).natAbs
def D0 {d : ℕ} (u : Fin d → ℤ) : ℕ := 2 + d * costL1 u
def Mnorm {d : ℕ} (u : Fin d → ℤ) : ℕ := 1 + d + costL1 u
def Lrad (d B : ℕ) : ℕ := d * (B + 1)
def sExp {d : ℕ} (B : ℕ) (u : Fin d → ℤ) : ℕ := Nat.size (Lrad d B * D0 u * Mnorm u)
def maxSteps {d : ℕ} (B : ℕ) (u : Fin d → ℤ) : ℕ := 4 * d * (d + 1) * (sExp B u + 1)
def etaDen (d : ℕ) : ℕ := 8 * d * (d + 1)
def gridG {d : ℕ} (B : ℕ) (u : Fin d → ℤ) : ℕ := 8 * d * etaDen d * 4 ^ (maxSteps B u)

def allRows {m d : ℕ} (H : Matrix (Fin m) (Fin d) ℤ) (u : Fin d → ℤ) : Fin (m + 1) → Fin d → ℤ :=
  Fin.snoc (fun i : Fin m => H i) u

def allRhs {m : ℕ} (b : Fin m → ℤ) (k : ℤ) : Fin (m + 1) → ℤ :=
  Fin.snoc b k

def rowOk {d : ℕ} (G D0n : ℕ) (P : Fin d → ℤ) (a : Fin d → ℤ) (rhs : ℤ) : Bool :=
  decide ((D0n : ℤ) * (a ⬝ᵥ P) ≤ (G : ℤ) * ((D0n : ℤ) * rhs + 1))

def findViolated {m d : ℕ} (G D0n : ℕ) (rows : Fin (m + 1) → Fin d → ℤ) (rhs : Fin (m + 1) → ℤ)
    (P : Fin d → ℤ) : Option (Fin (m + 1)) :=
  (List.finRange (m + 1)).find? fun i => !rowOk G D0n P (rows i) (rhs i)

def cutStep {d : ℕ} (G : ℕ) (P : Fin d → ℤ) (Q : Matrix (Fin d) (Fin d) ℤ) (a : Fin d → ℤ) :
    (Fin d → ℤ) × Matrix (Fin d) (Fin d) ℤ :=
  let v : Fin d → ℤ := Q *ᵥ a
  let q : ℤ := a ⬝ᵥ v
  let ed : ℕ := etaDen d
  let P' : Fin d → ℤ := fun j =>
    let step : ℕ := Nat.sqrt ((v j).natAbs ^ 2 * G / ((d + 1) ^ 2 * q.toNat))
    if 0 ≤ v j then P j - (step : ℤ) else P j + (step : ℤ)
  let num : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j =>
    ((ed + 1 : ℤ) ^ 2) * ((d : ℤ) ^ 2) * (((d : ℤ) + 1) * q * Q i j - 2 * v i * v j)
  let den : ℤ := ((ed : ℤ) ^ 2) * ((d : ℤ) ^ 2 - 1) * ((d : ℤ) + 1) * q
  let Q' : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j =>
    num i j / den + if i = j then (d : ℤ) else 0
  (P', Q')

def ellLoop {m d : ℕ} (G D0n : ℕ) (rows : Fin (m + 1) → Fin d → ℤ) (rhs : Fin (m + 1) → ℤ) :
    ℕ → (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℤ → Option (Fin d → ℤ)
  | 0, _, _ => none
  | fuel + 1, P, Q =>
    match findViolated G D0n rows rhs P with
    | none => some P
    | some i =>
      let a := rows i
      if a = 0 then none
      else
        let (P', Q') := cutStep G P Q a
        ellLoop G D0n rows rhs fuel P' Q'

def initQ (d B G : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  (((G : ℤ) * ((Lrad d B : ℤ) ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℤ))

def ellSearch {m d : ℕ} (B : ℕ) (H : Matrix (Fin m) (Fin d) ℤ) (b : Fin m → ℤ)
    (u : Fin d → ℤ) (k : ℤ) : Option (Fin d → ℤ) :=
  ellLoop (gridG B u) (D0 u) (allRows H u) (allRhs b k) (maxSteps B u + 1) 0
    (initQ d B (gridG B u))

def decide1D {m : ℕ} (B : ℕ) (H : Matrix (Fin m) (Fin 1) ℤ) (b : Fin m → ℤ)
    (u : Fin 1 → ℤ) (k : ℤ) : Bool :=
  let rows := allRows H u
  let rhs := allRhs b k
  let zeroOk := (List.finRange (m + 1)).all fun i =>
    if rows i 0 = 0 then decide (0 ≤ rhs i) else true
  let lo := (List.finRange (m + 1)).foldl (fun acc i =>
    let a := rows i 0
    if a < 0 then max acc (-(rhs i / (-a))) else acc) (-(B : ℤ))
  let hi := (List.finRange (m + 1)).foldl (fun acc i =>
    let a := rows i 0
    if 0 < a then min acc (rhs i / a) else acc) (B : ℤ)
  zeroOk && decide (lo ≤ hi)

def thresholdDecide {m d : ℕ} (B : ℕ) (H : Matrix (Fin m) (Fin d) ℤ) (b : Fin m → ℤ)
    (u : Fin d → ℤ) (k : ℤ) : Bool :=
  match d, H, u with
  | 0, _, _ => decide (0 ≤ k) && (List.finRange m).all fun i => decide (0 ≤ b i)
  | 1, H, u => decide1D B H b u k
  | _ + 2, H, u => (ellSearch B H b u k).isSome

end EllipsoidAlgo

namespace KernelMath

def binSearch (P : ℤ → Bool) : ℕ → ℤ → ℤ → ℤ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi) / 2
      if P mid then binSearch P fuel lo mid
      else binSearch P fuel (mid + 1) hi

def valBound {d : ℕ} (B : ℕ) (u : Fin d → ℤ) : ℕ :=
  B * EllipsoidAlgo.costL1 u

def boxOptVal {m d : ℕ} (B : ℕ) (H : Matrix (Fin m) (Fin d) ℤ) (b : Fin m → ℤ)
    (u : Fin d → ℤ) : ℤ :=
  let M : ℕ := valBound B u
  binSearch (EllipsoidAlgo.thresholdDecide B H b u) (Nat.size (2 * M) + 1) (-(M : ℤ)) (M : ℤ)

def boxSolve {m d : ℕ} (B : ℕ) (H : Matrix (Fin m) (Fin d) ℤ) (b : Fin m → ℤ)
    (c : Fin d → ℤ) : Fin d → ℤ :=
  let a := rowPerturb c
  let v0 := boxOptVal B H b a
  fun j => boxOptVal B H b (a + Pi.single j 1) - v0

abbrev boxIneqRows (N r : ℕ) : (Fin N ⊕ Fin r) ⊕ Fin r ≃ Fin (N + r + r) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def boxMatFin {N r : ℕ} (M : Matrix (Fin N) (Fin r) ℤ) : Matrix (Fin (N + r + r)) (Fin r) ℤ :=
  (boxMat M).submatrix (boxIneqRows N r).symm id

def boxRhsFin {N r : ℕ} (b : Fin N → ℤ) (U : ℤ) : Fin (N + r + r) → ℤ :=
  boxRhs b U ∘ (boxIneqRows N r).symm

def smallKernelSolve {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℤ) (h : Fin r → ℤ) (w : Fin N → ℤ) :
    (Fin N → ℤ) × (Fin r → ℤ) :=
  let U : ℕ := ∑ i : Fin r, (h i).natAbs
  let V : ℕ := ∑ j : Fin N, (w j).natAbs
  let z := boxSolve U (primalRows A) (primalRhs N h) w
  let lam := boxSolve V (boxMatFin Aᵀ) (boxRhsFin w (V : ℤ)) (-h)
  (z, lam)

end KernelMath

namespace TardosLoop

structure GJState (r N : ℕ) where
  M : Matrix (Fin r) (Fin N) ℤ
  E : Matrix (Fin r) (Fin r) ℤ
  pivots : List (Fin r × Fin N)

def findPivot {r N : ℕ} (st : GJState r N) : Option (Fin r × Fin N) :=
  let usedRows := st.pivots.map Prod.fst
  (List.finRange r).findSome? fun i =>
    if i ∈ usedRows then none
    else ((List.finRange N).find? fun j => decide (st.M i j ≠ 0)).map fun j => (i, j)

def gjPivot {r N : ℕ} (st : GJState r N) (i₀ : Fin r) (j₀ : Fin N) : GJState r N :=
  let s : ℤ := st.M i₀ j₀
  let M' : Matrix (Fin r) (Fin N) ℤ := Matrix.of fun i j =>
    if i = i₀ then s * st.M i₀ j else st.M i j - st.M i j₀ * (s * st.M i₀ j)
  let E' : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i l =>
    if i = i₀ then s * st.E i₀ l else st.E i l - st.M i j₀ * (s * st.E i₀ l)
  { M := M', E := E', pivots := (i₀, j₀) :: st.pivots }

def gjLoop {r N : ℕ} : ℕ → GJState r N → GJState r N
  | 0, st => st
  | fuel + 1, st =>
    match findPivot st with
    | none => st
    | some (i₀, j₀) => gjLoop fuel (gjPivot st i₀ j₀)

def gjRun {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℤ) : GJState r N :=
  gjLoop r { M := A, E := 1, pivots := [] }

def argMaxAbs {N : ℕ} (v : Fin (N + 1) → ℤ) : Fin (N + 1) :=
  (List.finRange (N + 1)).foldl (fun best j => if |v best| < |v j| then j else best) 0

def tardosVal {r : ℕ} : ∀ {N : ℕ}, Matrix (Fin r) (Fin N) ℤ → (Fin r → ℤ) → (Fin N → ℤ) → ℤ
  | 0, _, _, _ => 0
  | N + 1, A, h, w =>
    let st := gjRun A
    let k := st.pivots.length
    let R : Fin k → Fin r := fun t => (st.pivots.get t).1
    let B : Fin k → Fin (N + 1) := fun t => (st.pivots.get t).2
    let A' : Matrix (Fin k) (Fin (N + 1)) ℤ := A.submatrix R id
    let h' : Fin k → ℤ := h ∘ R
    let Einv : Matrix (Fin k) (Fin k) ℤ := st.E.submatrix R R
    let yB : Fin k → ℤ := Einvᵀ *ᵥ (w ∘ B)
    let w' : Fin (N + 1) → ℤ := w - A'ᵀ *ᵥ yB
    let j₀ := argMaxAbs w'
    let M : ℤ := |w' j₀|
    if M = 0 then yB ⬝ᵥ h'
    else
      let L : ℤ := ((k : ℤ) + 1) * (((N + 1 : ℕ) : ℤ) + 1)
      let c : Fin (N + 1) → ℤ := fun j => L * w' j / M
      let (_, lam) := KernelMath.smallKernelSolve A' h' c
      let s : Fin (N + 1) → ℤ := c - A'ᵀ *ᵥ lam
      match (List.finRange (N + 1)).find? fun i => decide (((N + 1 : ℕ) : ℤ) + 1 ≤ s i) with
      | none => yB ⬝ᵥ h'
      | some i₀ =>
        tardosVal (A.submatrix id i₀.succAbove) h (w ∘ i₀.succAbove)

def boxedOptVal {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (U : ℤ)
    (u : Fin n → ℤ) : ℤ :=
  let Ap := boxA T
  let hp := boxH T b U
  let wp := boxW (k := k) u
  let Wu : ℕ := Finset.univ.sup fun j : Fin (n + (k + n)) => (wp j).natAbs
  let Ud : ℤ := ((k + n : ℕ) : ℤ) * (Wu : ℤ)
  let vd := tardosVal (boxA Apᵀ) (boxH Apᵀ wp Ud) (boxW (k := n + (k + n)) (-hp))
  (Ud * (∑ j, (-hp) j) - vd) - U * (∑ j, u j)

def rowSolveMath {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (c : Fin n → ℤ) :
    Fin n → ℤ :=
  let Wb : ℕ := Finset.univ.sup fun i : Fin k => (b i).natAbs
  let U : ℤ := (n : ℤ) * (Wb : ℤ)
  let a := rowPerturb c
  let v0 := boxedOptVal T b U a
  fun j => boxedOptVal T b U (a + Pi.single j 1) - v0

end TardosLoop
end CongruencyTU.M03


