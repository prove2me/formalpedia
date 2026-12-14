-- Prove2me | Definitions.hex_97.hex_f4.Def_PolynomialPSM_StageCertificate
-- name    : PolynomialPSM_StageCertificate
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:29:21.662479+00:00
-- url     : https://prove2.me/theorems/97f49277-a4a1-5f8b-bb82-7628957d433e
-- title:
--   Integer stage and moment certificate for perfect CDS
-- statement:
--   A witness consists of a list of stage rows and inverse-moment columns. The integer tests check the stage regularity inequalities, every column fixed point and product bound, and the requested rational rate. All tests on the supplied lists use finite natural-number arithmetic.
-- source:
--   Kevin Bogner, accepted Prove2Me submission 0d1b4b7f-7fd4-4e6b-9eb5-c14bfa47c0c8, sections Staged.Integer, Staged.Check, Staged.Regularity, StageBridge and Bridge.Paper, https://prove2.me/theorems/cf6907c5-249e-57ff-be55-7191d6589f12 . Shared-tree construction due to Dmitry Grinko. Integer certificate interface generalized to arbitrary repeat counts.

import Mathlib.Data.Nat.Factorial.Basic

/-! Finite integer tests adapted from Kevin Bogner’s Prove2Me submission
0d1b4b7f-7fd4-4e6b-9eb5-c14bfa47c0c8, including the shared-tree construction of Dmitry Grinko.
The variable repeat counts and rate criterion are used to search for new exponents. -/
namespace Staged

structure Row where
  len : ℕ
  ar : ℕ
  q : ℕ
  c : ℕ
  h : ℕ
  copies : ℕ
  deriving Inhabited

structure Cell where
  level : ℕ
  split : ℕ
  fee : ℕ
  rise : ℕ
  powers : List (ℕ × ℕ)
  deriving Inhabited

def fitting (x : Row) (j : ℕ) (e : Cell) : Bool :=
  103^j * 100000000^128 ≤ e.level^128 * 100^j &&
  e.level^128 * 1^j ≤ 64^j * 100000000^128 &&
  100000000^j * 10000000000^128 ≤ e.split^128 * x.q^j &&
  (e.fee * 100000000^x.ar + e.split * e.level^x.ar) * 100000000 ≤
    e.level * 2^x.len * 10000000000 * 100000000^x.ar &&
  x.ar * e.split * e.level^(x.ar-1) ≤ e.rise * 2^x.len * 100000000^(x.ar-1)

namespace OffCheck

def scale : ℕ := 10000000000

/-- The subtree moment bound is M/D. -/
def M (x : Row) := x.h ^ x.ar
def D (x : Row) := 10000000 ^ x.ar

/-- The two bases are a/d and b/(d D). -/
def d (x : Row) := 100000000 * x.len
def a (x : Row) (i : ℕ) := (100000000 - x.q) * (2*(i+1))
def b (x : Row) (i : ℕ) := a x i * D x + x.q * M x * x.len

def power (n d j p : ℕ) : Bool :=
  Nat.ble (d^j * scale^128) (n^j * p^128)

def valid (x : Row) (j i : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (u,v) :: ps => power (a x i) (d x) j u &&
      power (b x i) (d x * D x) j v && valid x j (i+1) ps

def binom (n k : ℕ) := n.descFactorial k / k.factorial

def total (x : Row) (i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (u,v) :: ps =>
    binom x.len (i+1) * ((M x - D x)*u + D x*v) + total x (i+1) ps

end OffCheck
open OffCheck

def checkOff (x : Row) (j : ℕ) (ps : List (ℕ × ℕ)) (z : ℕ) : Bool :=
  Nat.beq ps.length x.len && valid x j 0 ps && Nat.ble (total x 0 ps) (M x*z)

namespace Verify

def test (x : Row) (j : ℕ) (e : Cell) : Bool :=
  fitting x j e && checkOff x j e.powers e.fee

def pass (j : ℕ) (x : Row) : List Row → List Cell → Bool
  | [], [e] => test x j e
  | a::p, e::es => test a j e && pass j x p es
  | _, _ => false

def num : List Row → List Cell → ℕ
  | a::p, e::es => e.rise ^ a.copies * num p es
  | _, _ => 1

def den : List Row → ℕ
  | [] => 1
  | a::p => 10000000000 ^ a.copies * den p


def totalLength : List Row → ℕ
  | [] => 0
  | x :: xs => x.len * x.copies + totalLength xs

def totalGrowth : List Row → ℕ
  | [] => 1
  | x :: xs => x.ar ^ x.copies * totalGrowth xs

def columnPasses (ds : List Row) (p : List Row) (x : Row) (c : ℕ × List Cell) : Bool :=
  let j := c.1
  let es := c.2
  1 ≤ j && j ≤ 128 && pass j x p es &&
    num p es ^ 128 * (2 ^ totalLength ds) ^ (128-j) ≤ totalGrowth ds ^ (128-j) * den p ^ 128

def columnsPass (ds : List Row) (p : List Row) : List Row → List (ℕ × List Cell) → Bool
  | [], [] => true
  | x::xs, c::cs => columnPasses ds p x c && columnsPass ds (p++[x]) xs cs
  | _, _ => false

end Verify

namespace Arithmetic
/-- Common denominators in the data table. -/
abbrev Q : ℕ := 100000000
abbrev C : ℕ := 100000
abbrev H : ℕ := 10000000
abbrev T : ℕ := 1000000

def Check (x : Row) : Prop :=
  1 ≤ x.len ∧ x.len ≤ 64 ∧ 1 ≤ x.ar ∧ x.ar ≤ 10 ∧ 4*x.ar ≤ 3*2^x.len ∧
  0 < x.q ∧ 4*x.q ≤ Q ∧ 150000 ≤ x.c ∧ x.c ≤ 300000 ∧
  10300000 ≤ x.h ∧ x.h ≤ 20000000 ∧
  ((Q-x.q)*1414214*C^x.ar + x.q*x.c^x.ar*T)*C < x.c*Q*T*C^x.ar ∧
  H*(Q^2*x.len*H^x.ar + (Q-x.q)^2*H^x.ar + x.q^2*x.h^x.ar*x.len) +
      Q^2*x.len*H^x.ar ≤ x.h*Q^2*x.len*H^x.ar + H*x.q^2*x.len*H^x.ar ∧
  4*x.ar*x.q^2*(x.c^2)^(x.ar-1) ≤ 3*Q^2*(C^2)^(x.ar-1) ∧
  x.ar*2^x.len*x.q^2*x.h^(x.ar-1) ≤ Q^2*H^(x.ar-1) ∧ 2*x.ar*x.q ≤ Q

instance (x : Row) : Decidable (Check x) := by unfold Check; infer_instance

end Arithmetic

/-- A finite witness for a lower bound u/v on the binary logarithmic growth per edge.
The two middle inequalities are the range conditions of the staged protocol. -/
def AdmitsRate (u v : ℕ) : Prop :=
  ∃ (xs : List Row) (cs : List (ℕ × List Cell)),
    (∀ x ∈ xs, Arithmetic.Check x) ∧ Verify.columnsPass xs [] xs cs = true ∧
    0 < Verify.totalLength xs ∧
    ((2 : ℕ)^Verify.totalLength xs)^251 < (Verify.totalGrowth xs)^1000 ∧
    (Verify.totalGrowth xs)^3 ≤ 2^Verify.totalLength xs ∧
    ((2 : ℕ)^Verify.totalLength xs)^u ≤ (Verify.totalGrowth xs)^v

end Staged


