-- Prove2me | Definitions.hex_8f.hex_c5.Def_CongruencyTU_Lemma7Flat
-- name    : CongruencyTU_Lemma7Flat
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-12-13T08:33:02.63904+00:00
-- url     : https://prove2.me/theorems/8fc584b6-e1a2-5549-865d-42c5d682675f
-- title:
--   Indexed tableau algorithm and trace bounds for the TU decomposition lemma
-- statement:
--   The reference algorithm starts with the input matrix above an identity block and the difference of the two feasible points as residual. It scans for a direction, eliminates conflicting rows by pivoting, and records a direction and multiplicity at each outer step. The output lists all directions in order followed by the multiplicities. TraceBound specifies uniform bounds on residuals, tableau entries, ray coordinates and partial dot products.
-- source:
--   Auxiliary formalization for Lemma 7, p. 5 of Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The reference algorithm and its implementation split are specific to this Lean development.

import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.Range
import Mathlib.Algebra.Order.Ring.Int

/-! Reference algorithm for the decomposition in Lemma 7.
The tableau starts with the input matrix stacked above the identity.
Each outer step records a direction and multiplicity, then updates the residual.
The inner ray search and outer loop each use n rounds, with ties broken by index. -/

set_option autoImplicit false

namespace CongruencyTURam.M01F

abbrev Tb := ℕ → ℕ → ℤ
abbrev Vc := ℕ → ℤ

/-- `Σ_{l' < l} X h l' · u l'`. -/
def dotP (X : Tb) (u : Vc) (h : ℕ) : ℕ → ℤ
  | 0 => 0
  | l + 1 => dotP X u h l + X h l * u l

def mv (n : ℕ) (X : Tb) (u : Vc) : Vc := fun h => dotP X u h n

def fmag (z : ℤ) : ℤ := if 0 ≤ z then z else 0 - z

/-- First `l` with `ok l` (or `-1`). -/
def first (ok : ℕ → Bool) : ℕ → ℤ
  | 0 => -1
  | l + 1 => if 0 ≤ first ok l then first ok l else if ok l then (l : ℤ) else first ok l

/-- Earliest `h` minimising `wt` among `ok h`, with its weight (or `(-1, 0)`). -/
def scanMin (ok : ℕ → Bool) (wt : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (-1, 0)
  | h + 1 =>
    if ok h then
      (if (scanMin ok wt h).1 ≤ -1 then ((h : ℤ), wt h)
       else if (scanMin ok wt h).2 ≤ wt h then scanMin ok wt h else ((h : ℤ), wt h))
    else scanMin ok wt h

def piv (X : Tb) (i j : ℕ) : Tb := fun h l => X h l - X i j * X h j * X i l

/-! ## The ray search -/

structure RS where
  X : Tb
  done : ℤ
  a : Vc

def selOk (k : ℕ) (X : Tb) (u : Vc) (l : ℕ) : Bool := decide (X (k + l) l = 1 ∧ u l ≠ 0)

def conflOk (a v : Vc) (h : ℕ) : Bool := decide (a h * v h ≤ 0 ∧ a h ≠ 0)

def sgnF (z : ℤ) : ℤ := if 0 ≤ z then 1 else -1

def roundF (k n : ℕ) (u : Vc) (st : RS) : RS :=
  if first (selOk k st.X u) n ≤ -1 then ⟨st.X, 1, st.a⟩
  else
    let jn := (first (selOk k st.X u) n).toNat
    let a : Vc := fun h => sgnF (u jn) * st.X h jn
    let c := (scanMin (conflOk a (mv n st.X u)) (fun h => fmag (mv n st.X u h)) (k + n)).1
    if c ≤ -1 then ⟨st.X, 2, a⟩ else ⟨piv st.X c.toNat jn, 0, a⟩

def rstep (k n : ℕ) (u : Vc) (st : RS) : RS := if st.done ≤ 0 then roundF k n u st else st

def rayRes (k n : ℕ) (u : Vc) (X : Tb) : Vc :=
  if ((rstep k n u)^[n] ⟨X, 0, fun _ => 0⟩).done ≤ 1 then fun _ => 0
  else ((rstep k n u)^[n] ⟨X, 0, fun _ => 0⟩).a

/-! ## The outer loop -/

structure OS where
  X : Tb
  r : Vc

def hitOk (a : Vc) (h : ℕ) : Bool := decide (a h ≠ 0)

def pcOk (X : Tb) (i l : ℕ) : Bool := decide (X i l ≠ 0)

def stepF (k n : ℕ) (s : OS) : OS × Vc × ℤ :=
  let a := rayRes k n s.r s.X
  let p := scanMin (hitOk a) (fun h => fmag (mv n s.X s.r h)) (k + n)
  if p.1 ≤ -1 then (s, fun _ => 0, 0)
  else
    let i := p.1.toNat
    let j := first (pcOk s.X i) n
    (⟨if j ≤ -1 then s.X else piv s.X i j.toNat, fun l => s.r l - p.2 * a (k + l)⟩,
      fun l => a (k + l), p.2)

def ostep (k n : ℕ) (s : OS) : OS := (stepF k n s).1

def pieceAt (k n : ℕ) (s₀ : OS) (t : ℕ) : Vc × ℤ := (stepF k n ((ostep k n)^[t] s₀)).2

/-- The initial state from the input list `[k, n] ++ T ++ b ++ x₀ ++ y`. -/
def initOS (k n : ℕ) (I : List ℤ) : OS where
  X := fun h l => if h < k then I.getD (2 + h * n + l) 0 else if h - k = l then 1 else 0
  r := fun l => I.getD (2 + k * n + k + n + l) 0 - I.getD (2 + k * n + k + l) 0

def outF (k n : ℕ) (s₀ : OS) : List ℤ :=
  ((List.range n).flatMap fun t => (List.range n).map fun l => (pieceAt k n s₀ t).1 l) ++
    (List.range n).map fun t => (pieceAt k n s₀ t).2

/-- Bounds at every outer iteration and every inner ray-search iteration. -/
def TraceBound (k n : ℕ) (I : List ℤ) (x₀ y : Fin n → ℤ) : Prop :=
  ∀ R : ℤ, 0 ≤ R → (∀ l, |y l - x₀ l| ≤ R) → ∀ t : ℕ,
    let s := (ostep k n)^[t] (initOS k n I)
    (∀ l < n, |s.r l| ≤ R) ∧
    (∀ h < k + n, ∀ l < n, |s.X h l| ≤ 1) ∧
    (∀ h < k + n, ∀ l ≤ n, |dotP s.X s.r h l| ≤ (l : ℤ) * R) ∧
    (∀ h < k + n, |rayRes k n s.r s.X h| ≤ 1) ∧
    ∀ q : ℕ, let st := (rstep k n s.r)^[q] ⟨s.X, 0, fun _ => 0⟩
      (∀ h < k + n, ∀ l < n, |st.X h l| ≤ 1) ∧
      (∀ h < k + n, ∀ l ≤ n, |dotP st.X s.r h l| ≤ (l : ℤ) * R)

end CongruencyTURam.M01F


