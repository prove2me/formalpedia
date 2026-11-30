-- Prove2me | Definitions.hex_8a.hex_40.Def_ContiguousCake597_Approximate_HDLine
-- name    : ContiguousCake597_Approximate_HDLine
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:05:19.826333+00:00
-- url     : https://prove2.me/theorems/8a400de6-6192-4f15-997f-72f99dbb3fc9
-- title:
--   The line graph of an End-of-Line instance
-- statement:
--   For Boolean circuits $S,P:\{0,1\}^n\to\{0,1\}^n$, the line graph has vertex set $\{0,\dots,2^n-1\}$. A vertex $u$ is identified with its little-endian $n$-bit string. There is an edge $u\to v$ if and only if
--   $$u\ne v,\qquad S(u)=v,\qquad P(v)=u.$$
--   The file also defines the conversions between numbers and bit strings and proves that they are mutually inverse on $[0,2^n)$.
-- source:
--   Kawase–Roy–Sanpui STOC 2027 #597 §3 cites PPAD-hardness of threshold games (Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149, Thm 4.23, via StrongSperner §3.1–3.2); this chain proves it directly from End-of-Line

import Definitions.hex_00.hex_1b.Def_ContiguousCake597_Approximate_HDTypes
import Definitions.hex_55.hex_29.Def_QuasiStrictNE_EOLSolution

namespace ContiguousCake597.Approximate.HD

/-- The `n` low bits of `u`, little-endian. -/
def bitsN (n u : ℕ) : List Bool := List.ofFn (fun i : Fin n => u.testBit i)

/-- The number of a little-endian bit list. -/
def numB (l : List Bool) : ℕ := l.foldr (fun b acc => b.toNat + 2 * acc) 0

theorem numB_cons (b : Bool) (l : List Bool) : numB (b :: l) = b.toNat + 2 * numB l := rfl

theorem numB_lt (l : List Bool) : numB l < 2 ^ l.length := by
  induction l with
  | nil => simp [numB]
  | cons b l ih =>
    rw [numB_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem bitsN_succ (n u : ℕ) : bitsN (n + 1) u = u.testBit 0 :: bitsN n (u / 2) := by
  simp only [bitsN, List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.cons.injEq, true_and]
  congr 1
  funext i
  rw [Nat.testBit_div_two]

theorem length_bitsN (n u : ℕ) : (bitsN n u).length = n := by simp [bitsN]

theorem bitsN_numB (l : List Bool) : bitsN l.length (numB l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, bitsN_succ, numB_cons]
    have h2 : (b.toNat + 2 * numB l) / 2 = numB l := by cases b <;> simp <;> omega
    rw [h2, ih]
    cases b <;> simp [Nat.testBit_zero]

theorem numB_bitsN (n u : ℕ) : numB (bitsN n u) = u % 2 ^ n := by
  induction n generalizing u with
  | zero => simp [bitsN, numB, Nat.mod_one]
  | succ n ih =>
    rw [bitsN_succ, numB_cons, ih, pow_succ, mul_comm (2 ^ n) 2, Nat.mod_mul]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [Nat.testBit_zero, h]

theorem bitsN_numB' (n : ℕ) (l : List Bool) (h : l.length = n) : bitsN n (numB l) = l := by
  subst h; exact bitsN_numB l

theorem numB_bitsN_of_lt (n u : ℕ) (h : u < 2 ^ n) : numB (bitsN n u) = u := by
  rw [numB_bitsN, Nat.mod_eq_of_lt h]

/-- The edge relation of the line graph: `u → v` iff `u ≠ v`, `S(u) = v` and `P(v) = u`. -/
def eolEdge (S P : ConstrSOSP.Circuit) (u v : ℕ) : Prop :=
  u < 2 ^ S.n ∧ v < 2 ^ S.n ∧ u ≠ v ∧ S.eval (bitsN S.n u) = bitsN S.n v ∧
    P.eval (bitsN S.n v) = bitsN S.n u

instance (S P : ConstrSOSP.Circuit) (u v : ℕ) : Decidable (eolEdge S P u v) := by
  unfold eolEdge; infer_instance

/-- Successor: `v = num (S (bits u))`, kept iff `u → v` is an edge. -/
def eolNxt (S P : ConstrSOSP.Circuit) (u : ℕ) : Option ℕ :=
  if eolEdge S P u (numB (S.eval (bitsN S.n u))) then some (numB (S.eval (bitsN S.n u))) else none

/-- Predecessor: `u = num (P (bits v))`, kept iff `u → v` is an edge. -/
def eolPrv (S P : ConstrSOSP.Circuit) (v : ℕ) : Option ℕ :=
  if eolEdge S P (numB (P.eval (bitsN S.n v))) v then some (numB (P.eval (bitsN S.n v))) else none

theorem eolNxt_eq_some (S P : ConstrSOSP.Circuit) (u v : ℕ) :
    eolNxt S P u = some v ↔ eolEdge S P u v := by
  unfold eolNxt
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact h
    · intro h'; rw [h'.2.2.2.1, numB_bitsN_of_lt _ _ h'.2.1]
  · simp only [false_iff]
    intro h'; apply h; rw [h'.2.2.2.1, numB_bitsN_of_lt _ _ h'.2.1]; exact h'

theorem eolPrv_eq_some (S P : ConstrSOSP.Circuit) (u v : ℕ) :
    eolPrv S P v = some u ↔ eolEdge S P u v := by
  unfold eolPrv
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact h
    · intro h'; rw [h'.2.2.2.2, numB_bitsN_of_lt _ _ h'.1]
  · simp only [false_iff]
    intro h'; apply h; rw [h'.2.2.2.2, numB_bitsN_of_lt _ _ h'.1]; exact h'

/-- The line graph of the End-of-Line instance `(S, P)` on `{0, …, 2^n - 1}`, `n = S.n`. -/
def eolGraph (S P : ConstrSOSP.Circuit) : LineGraph where
  V := 2 ^ S.n
  nxt := eolNxt S P
  prv := eolPrv S P
  nxt_lt := fun u v h => by
    rw [eolNxt_eq_some] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩
  nxt_prv := fun u v => by rw [eolNxt_eq_some, eolPrv_eq_some]

/-! ## HP: integer PL labelling, factor `F = 64`

For a fine point `y`, `G(y) = Σ_{u < 64} dir(col(q_u y))` with `q_u(y)_i = (y_i + u) / 64`. This is
exactly the Kuhn interpolation `Σ_t weight_t · dir(col v_t)` of HARD_DESIGN §3 (the vertex
`base + 1[r > 63 - u]` is the Kuhn vertex with `#{i | r_i > 63 - u}` increments, and the number of
levels giving vertex `v_t` is its integer weight); this form needs no sorting and no tie-break. -/

end ContiguousCake597.Approximate.HD


